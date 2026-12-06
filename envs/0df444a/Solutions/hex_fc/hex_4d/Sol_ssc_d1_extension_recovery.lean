-- Prove2me | solution 1 for ssc_d1_extension_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:43.26483+00:00
-- url     : https://prove2.me/submissions/a8138d3d-ab59-4295-abff-ab0bb466d66d

import Definitions.hex_20.hex_49.Def_SscTowerJets
import Theorems.hex_bf.hex_3c.Thm_ssc_d1_tapered_recovery
import Theorems.hex_17.hex_85.Thm_ssc_d1_linear_substitution

theorem solution {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) {f : Polynomial ℚ} (mon : f.Monic) (ell j i : ℕ)
    (F : Polynomial (Ssc.D1.CoefficientTower f ell)) (degree : F.natDegree ≤ M*(2*2^a-1))
    (data : Ssc.D1.Grid a → Polynomial (Ssc.D1.CoefficientTower f ell)) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let coord := Ssc.D1.coordinateLinear mon ell j i
    let shift := fun t => Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X
    (∀ t ∈ nodes, ∀ k < order t, padicNorm 2 (coord ((data t).coeff k) -
      coord ((F.comp ((shift t).map (algebraMap ℚ _))).coeff k)) ≤
      1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.recoverLocalJets rep u h (fun t => Ssc.D1.projectPolynomial coord (data t)) -
      coord (F.eval 0)) ≤ 1/(2:ℚ)^p := by
  let coord := Ssc.D1.coordinateLinear mon ell j i
  let G := Ssc.D1.projectPolynomial coord F
  let shift := fun t : Ssc.D1.Grid a =>
    Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X
  have deg : G.natDegree ≤ M*(2*2^a-1) := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [show G.coeff k=coord (F.coeff k) from rfl,Polynomial.coeff_eq_zero_of_natDegree_lt (degree.trans_lt hk),map_zero]
  have atZero : G.eval 0=coord (F.eval 0) := by
    simp only [← Polynomial.coeff_zero_eq_eval_zero]
    rfl
  dsimp only
  intro error
  rw [← atZero]
  apply ssc_d1_tapered_recovery u M p hu uM rep lift G deg
  intro t ht k hk
  have e := error t ht k hk
  change padicNorm 2 (coord ((data t).coeff k) - (G.comp (shift t)).coeff k) ≤ _
  rw [show G.comp (shift t) = Ssc.D1.projectPolynomial coord (F.comp ((shift t).map (algebraMap ℚ _))) from
    (ssc_d1_linear_substitution coord F (shift t)).symm]
  exact e
