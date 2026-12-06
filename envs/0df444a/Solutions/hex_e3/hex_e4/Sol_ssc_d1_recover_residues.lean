-- Prove2me | solution 1 for ssc_d1_recover_residues
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:43.091931+00:00
-- url     : https://prove2.me/submissions/84bed718-ace4-45bd-aac5-54cc94631b04

import Definitions.hex_92.hex_ea.Def_SscResidues
import Theorems.hex_e0.hex_92.Thm_ssc_d1_rational_residue
import Theorems.hex_4d.hex_f1.Thm_ssc_d1_residue_accuracy
import Theorems.hex_bf.hex_3c.Thm_ssc_d1_tapered_recovery
private theorem jetCoeff {p : ℕ} (q k : ℕ) (hk : k<q) (data : ℕ → ZMod (2^p)) :
    (Ssc.D1.jetFromResidues q data).coeff k = ((data k).val:ℚ) := by
  simp [Ssc.D1.jetFromResidues,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hk]

theorem solution {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u≤M)
    (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ z, (rep z:Ssc.D1.Grid a)=z)
    (F : Polynomial ℚ) (degree : F.natDegree≤M*(2*2^a-1)) (integral : F.eval 0 ∈ Ssc.D1.dyadicIntegers)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0<order t)
    let exact := fun t => F.comp (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)
    (∀ t ∈ nodes, ∀ k < order t, ∃ x : Ssc.D1.dyadicIntegers, (x:ℚ)=(exact t).coeff k ∧
      Ssc.D1.residueHom (Ssc.D1.nodePrecision u M p t) x=data t k) →
    Ssc.D1.recoverResidues u M p rep data = Ssc.D1.rationalResidue p (F.eval 0) := by
  let h := (3*M+u-1)/u
  let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
  let jets := fun t => Ssc.D1.jetFromResidues (order t) (data t)
  let output := Ssc.D1.recoverLocalJets rep u h jets
  dsimp only
  intro given
  have distance : padicNorm 2 (output-F.eval 0)≤1/(2:ℚ)^p := by
    apply ssc_d1_tapered_recovery u M p hu uM rep lift F degree jets
    intro t ht k hk
    obtain ⟨x,exactX,coded⟩ := given t ht k hk
    let bits := Ssc.D1.nodePrecision u M p t
    let value : Ssc.D1.dyadicIntegers := (data t k).val
    have correct : Ssc.D1.residueHom bits value = data t k := by
      dsimp only [value]
      rw [map_natCast,ZMod.natCast_zmod_val]
    have near := (ssc_d1_rational_residue bits value x).2.mp (correct.trans coded.symm)
    change padicNorm 2 ((Ssc.D1.jetFromResidues (order t) (data t)).coeff k - _)≤_
    rw [jetCoeff _ _ hk,←exactX]
    exact near
  exact ((ssc_d1_residue_accuracy p output (F.eval 0)).mpr ⟨integral,distance⟩).2.2
