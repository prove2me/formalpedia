-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.OneLevel.exists_gLevH
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:44:39.518303+00:00
-- url     : https://prove2.me/submissions/9a476570-0f4b-4366-80c7-da7cfb1d224e

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfIffUnitaryDecoration
import Definitions.hex_c7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GloRhoZeroOfCompat
import Definitions.hex_42.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimesOverPlaces
import Definitions.hex_c5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricLevelBoundLe
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
import Definitions.hex_f4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChrLast
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_c8.hex_27.Thm_Formalism_L2_Col_T_notMem_vGs
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_78.hex_93.Thm_Formalism_L2_Col_mem_plUnder_iff_norm
import Theorems.hex_2e.hex_14.Thm_Formalism_L2_Col_rll_mem_baseLb
import Theorems.hex_cb.hex_5c.Thm_GlobalTheory_Mem_LastGrp_inJSym_of_prX
import Theorems.hex_86.hex_1c.Thm_GlobalTheory_Mem_LastGrp_mem_levG_last
import Theorems.hex_f2.hex_25.Thm_GlobalTheory_Mem_LevStd_levU_prod_glevH
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_Mem_TypePrimes_primes_over_places
import Theorems.hex_eb.hex_8d.Thm_GlobalTheory_Proof_LastStepChar_chr_last
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_SplitResidue_exists_residue_equiv
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
section Col
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end Col
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
section Col
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end Col
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
theorem GlobalTheory.Mem.LastGrp.levG_le_JSymG : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ), X.Ok → Pr.Ok → IsSel X sel → L.Ok Ch sel mu cst G m2 → cst.sharp = true → ∀ (j : ℕ), j + 1 = R.m → ∀ (b : L.β j) (w : {w // w ∈ Pr.vGs}) (κ : Type) [Field κ] (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* κ) (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)), M ∈ (L.levG j b w).H → Matrix.GeneralLinearGroup.map e.toRingHom M ∈ JSymG κ (R.N j) R.k (rSD R) R.t false := by
  intro X Pr R Ch sel S mu cst L G m2 hX hPr hSel hL hs j hj b w κ _ e M hM
  letI : StarRing X.E := X.starE
  have hm := hL.hm
  obtain rfl : j = m2 + 1 := by omega
  have hc : cOf R (m2 + 1) = 0 := by
    unfold cOf
    omega
  have hq : qOf w.1 ≠ 0 := fun h => TopStep.qOf_ne_zero (P := w.1) (by rw [h]; simp)
  have hP : ((qOf w.1 : ℕ) : 𝓞 X.E) ∈ w.1.asIdeal := Ideal.absNorm_mem _
  have hr : R.r = rSym R.k (rSD R) := by
    obtain ⟨a, ha⟩ := R.m_even
    unfold Ranks.r rSym rSD
    omega
  have ht : 0 < R.t := by
    have := R.three_m_lt_t
    omega
  have hn : R.r ≤ R.N (m2 + 1) := by
    unfold Ranks.r Ranks.N
    rw [mul_add, mul_one]
    omega
  have key : ∀ A : GL (Fin (R.N (m2 + 1))) (𝓞 X.E ⧸ w.1.asIdeal), A ∈ (L.levG (m2 + 1) b w).H →
      InJSym R.k (rSD R) R.t false ((A.1).map e.toRingHom) := by
    intro A hA
    obtain ⟨g, hg, hred⟩ := (hL.grpG _ b w A).1 hA
    unfold prCat at hg
    rw [hL.last_h] at hg
    obtain ⟨ρ, hρ, hx⟩ := hg
    have hJ : ρ ∈ Jat (Pr := Pr) cst.sharp (m2 + 1) w.1 := by simpa [Loc.Cbe] using hρ.2
    unfold Jat at hJ
    rw [if_pos w.2, if_pos hs] at hJ
    exact inJSym_of_prX hq hP hc hr ht hn hJ hx e.toRingHom A.1 hred
  refine ⟨key M hM, ?_⟩
  rw [← map_inv]
  exact key _ (inv_mem hM)
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.OneLevel
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
  {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {Gc : ChGlob X R.m} {m2 : ℕ}
set_option maxHeartbeats 1000000
theorem solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hL : L.Ok Ch sel mu cst Gc m2) (hsh : cst.sharp = true)
    (hc : Formalism.BasicNotions.CMData X.F X.E) {j : ℕ} (hj : j + 1 = R.m) [NeZero (R.N j)] (b : L.β j) (u : Pr.Word) (σ : X.K →+* ℂ)
    {Jm : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
    (J : StepLevel X.F X.E hc.sig Jm T f bad) (G : GLoc X.F X.E hc.sig Pr.g) (hJm : Jm = 1) (hpi : G.piG = Pr.piG)
    (hpsi : ∀ a v h (w : {w // w ∈ Pr.vGs}), w.1.under (𝓞 X.F) = v → ∀ n : ℕ,
      G.psi0 a v h (n : kv X.F v) = σ (Ch.psi0 w (n : 𝓞 X.E ⧸ w.1.asIdeal)))
    (hchi : ∀ a v h (w : {w // w ∈ Pr.vGs}), w.1.under (𝓞 X.F) = v → ∀ (s : Fin R.m) (n : ℕ) (c : (𝓞 X.E ⧸ w.1.asIdeal)ˣ),
      (c : 𝓞 X.E ⧸ w.1.asIdeal) = n → G.chiB a v h s.1 (n : kv X.F v) = σ ((Ch.chi s w c : X.Kˣ) : X.K))
    (hLb : ∀ x, x ∈ J.Lb ↔ ∀ i : Fin (R.N j), ∃ r : 𝓞 X.E, x i = (r : X.E) ∧ (i.1 + 1 = R.N j → Pr.piT u ∣ r))
    (hU : J.U = levU hc (R.N j) (Pr.vT u) Pr.vGs (L.levG j b).grp)
    (hχ : ∀ x : J.U, ∃ (hJ : x.1 ∈ J0 hc (R.N j) (Pr.vT u)) (hm : (redG hc (R.N j) (Pr.vT u) Pr.vGs ⟨x.1, hJ⟩)⁻¹ ∈ (L.levG j b).grp),
      ((J.chi x : ℂˣ) : ℂ) = σ (((L.levG j b).chr ⟨_, hm⟩ : X.Kˣ) : X.K)) :
    ∃ (lamJ : ∀ (a : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)), (Pr.g a : 𝓞 X.F) ∈ v.asIdeal →
      JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false →* ℂˣ)
      (V : GLevH J G (fun _ v _ => JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false) lamJ),
      (∀ a v h, V.fr a v h = 1) ∧
      ∀ a v h M, ((lamJ a v h M : ℂˣ) : ℂ) = lamSym (G.psi0 a v h) (G.chiB a v h) R.k (rSD R) R.t j M.1.1 := by
  classical
  obtain ⟨wOf, hwOf, hwP, hprod⟩ := _root_.GlobalTheory.Mem.TypePrimes.primes_over_places X Pr hc hPr
  have hres := fun a v h => _root_.GlobalTheory.SplitResidue.exists_residue_equiv X.F X.E v (wOf a v h).1 (G.phi a v h) (X.conjO (Pr.piG a))
    (fun t => congrArg Prod.fst (G.sp_alg a v h t)) (by
      have := G.sp_pi a v h
      rw [hpi] at this
      exact this) (hwP a v h).1
  choose ρ e hρ hρe using hres
  have hback : ∀ a v h (M : GL (Fin (R.N j)) (kv X.F v)), Matrix.GeneralLinearGroup.map (e a v h).toRingHom
      (Matrix.GeneralLinearGroup.map (e a v h).symm.toRingHom M) = M := fun a v h M => by
    ext i i'
    exact (e a v h).apply_symm_apply _
  have hH : ∀ a v h M, M ∈ (L.levG j b (wOf a v h)).H ↔
      Matrix.GeneralLinearGroup.map (e a v h).toRingHom M ∈ JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false := fun a v h M =>
    ⟨_root_.GlobalTheory.Mem.LastGrp.levG_le_JSymG Ch sel mu cst L Gc m2 hX hPr hsel hL hsh j hj b _ _ (e a v h) M,
      _root_.GlobalTheory.Mem.LastGrp.mem_levG_last Ch sel mu cst L Gc m2 hX hPr hsel hL hsh j hj b _ _ (e a v h) M⟩
  let lamw : ∀ w : {w // w ∈ Pr.vGs}, (L.levG j b w).H →* ℂˣ := fun w => (Units.map (σ : X.K →* ℂ)).comp (L.levG j b w).lam
  let back : ∀ a v h, JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false →* (L.levG j b (wOf a v h)).H := fun a v h =>
    ((Matrix.GeneralLinearGroup.map (e a v h).symm.toRingHom).comp (Subgroup.subtype _)).codRestrict _ fun M =>
      (hH a v h _).2 ((hback a v h M.1).symm ▸ M.2)
  have hB := basePi_of_ok hX hPr u
  obtain ⟨V, hV⟩ := _root_.GlobalTheory.Mem.LevStd.levU_prod_glevH X.F X.E hc (R.N j) (Pr.vT u) Pr.vGs T f bad Pr.g Jm J G (fun w => (L.levG j b w).H) lamw
    (fun _ v _ => JSymG (kv X.F v) (R.N j) R.k (rSD R) R.t false) (fun a v h => (lamw (wOf a v h)).comp (back a v h)) wOf e hJm
    (by
      ext x
      rw [hLb, rll_mem_baseLb]
      have hl : (lastIdx (R.N j)).1 + 1 = R.N j := by have := NeZero.pos (R.N j); simp only [lastIdx]; omega
      constructor
      · intro h
        choose r h1 h2 using h
        exact ⟨r, fun i => (h1 i).symm, (hB.dvd _).2 (h2 _ hl)⟩
      · rintro ⟨r, h1, h2⟩ i
        refine ⟨r i, (h1 i).symm, fun hi => ?_⟩
        obtain rfl : i = lastIdx (R.N j) := Fin.ext (by omega)
        exact (hB.dvd _).1 h2) hU
    (fun x => by
      obtain ⟨hJ, hm, h⟩ := hχ x
      apply Units.ext
      rw [h]
      refine (congrArg (fun z : X.Kˣ => σ z) (MonoidHom.finsetProd_apply _ _ _)).trans ?_
      rw [Units.coe_prod, map_prod, Units.coe_prod]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← map_inv (lamw w)]
      rfl)
    (fun a v h hv => rls_T_notUnder hPr u v
      ((mem_plUnder_iff_norm hc (rls_vT_iff hX hPr u) (Pr.T u) (hPr.piT_norm u) v).1 hv)
      ⟨(wOf a v h).1, (wOf a v h).2, (hwOf a v h _).2 rfl⟩)
    hwOf hprod
    (fun a v h z => ⟨hρ a v h z ▸ (ρ a v h z).2, by
      rw [← hρe]
      exact congrArg _ (Subtype.ext (hρ a v h z).symm)⟩)
    hH
    (fun a v h M M' hM => congrArg (lamw (wOf a v h)) (Subtype.ext (by
      show Matrix.GeneralLinearGroup.map (e a v h).symm.toRingHom M'.1 = M.1
      rw [hM]
      ext i i'
      exact (e a v h).symm_apply_apply _)))
  refine ⟨_, V, hV, fun a v h M => ?_⟩
  have := _root_.GlobalTheory.Proof.LastStepChar.chr_last Ch sel mu cst L Gc m2 hX hPr hsel hL hsh j hj b _ _ (e a v h) σ (G.psi0 a v h) (G.chiB a v h)
    (fun c => by
      obtain ⟨n, rfl⟩ := (hwP a v h).2.2 c
      rw [map_natCast]
      exact hpsi a v h _ (hwP a v h).2.1 n)
    (fun s c => by
      obtain ⟨n, hn⟩ := (hwP a v h).2.2 c
      rw [hn, map_natCast]
      exact hchi a v h _ (hwP a v h).2.1 s n c hn) (back a v h M)
  refine this.trans (congrArg _ ?_)
  exact congrArg Units.val (hback a v h M.1)
