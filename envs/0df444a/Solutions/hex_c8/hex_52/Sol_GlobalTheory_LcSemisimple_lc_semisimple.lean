-- Prove2me | solution 1 for GlobalTheory.LcSemisimple.lc_semisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:38:11.519289+00:00
-- url     : https://prove2.me/submissions/912af7c7-d4ae-47f3-838c-9962f62deb0b

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGradedStatement
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAddStatement
import Definitions.hex_42.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvalues
import Theorems.hex_a2.hex_37.Thm_GlobalTheory_LcSemisimple_chain_aeval_mem
import Theorems.hex_82.hex_0a.Thm_GlobalTheory_LcSemisimple_aeval_intertwine
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_LcSemisimple_semisimple_of_aeval
import Theorems.hex_12.hex_d8.Thm_GlobalTheory_BK_BKDat_smul_mem_Mext
import Theorems.hex_64.hex_35.Thm_GlobalTheory_BK_E_pow_mul_Ezpow_neg
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_14.hex_19.Thm_GlobalTheory_BK_Ezpow_neg_mul
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_22.hex_14.Thm_GlobalTheory_BK_PhiMod_cls_eq_zero_iff
import Theorems.hex_e3.hex_d6.Thm_GlobalTheory_BK_PhiMod_smul_mem_ext_of_basis
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_98.hex_68.Thm_GlobalTheory_BK_mem_divE
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE
import Theorems.hex_b5.hex_00.Thm_GlobalTheory_T_eulerE_add_smul_mem_eisenstein_shift_graded
import Theorems.hex_da.hex_e1.Thm_GlobalTheory_T_mem_analytic_filtration_iff_lattice_filtration_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcSemisimple
namespace GlobalTheory.LcSemisimple
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ) (D : BKDat O K l e a ι η H), ∀ U : Finset ℤ, D.jumps ⊆ U → GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.Semisimple D U := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ η H D U hU
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[l] K).injective
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne e)
  set Lan := D.ext (Rpi O K l e) with hLan
  let F : ℤ → Submodule K (Vec K a ι) := fun j => (shiftE l e j Lan).restrictScalars K
  let lam : ℤ → K := fun j => ((-j * e * l : ℤ) : K)
  let J : Finset ℤ := (GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.shifts U η).image (fun n => -n)
  have hp : ∏ j ∈ J, (Polynomial.X - Polynomial.C (lam j)) =
      ∏ n ∈ GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.shifts U η, (Polynomial.X - Polynomial.C (((n * e * l : ℤ) : K))) := by
    rw [Finset.prod_image (fun x _ y _ h => neg_injective h)]
    simp [lam]
  have hstep : ∀ j, ∀ x ∈ F j, D.EN x - lam j • x ∈ F (j + 1) := by
    intro j x hx
    have h1 := GlobalTheory.T.eulerE_add_smul_mem_eisenstein_shift_graded O K l e a ι η H D j x hx
    have h2 : D.EN x - lam j • x = D.EN x + ((j * e * l : ℤ) : K) • x := by
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      simp only [lam]
      push_cast
      ring
    rw [h2]
    exact h1
  have hb : F η ≤ D.Man := by
    intro x hx
    have h1 := D.smul_mem_Mext (A_le_Rpi l e) ((mem_shiftE).1 hx)
    rwa [smul_smul, E_pow_mul_Ezpow_neg, one_smul] at h1
  have ha : divE l e η D.Man ≤ F (-((η : ℤ) + H)) := by
    intro x hx
    have h1 := D.smul_mem_ext_of_basis (c := E K l e ^ H) (fun i => D.lower _ (D.bas_mem_M i))
      (A_le_Rpi l e) ((mem_divE).1 hx)
    show Ezpow K l e (-(-((η : ℤ) + H))) • x ∈ Lan
    rwa [neg_neg, Ezpow_add, Ezpow_natCast, Ezpow_natCast, mul_comm, mul_smul]
  have hJ : ∀ j, -((η : ℤ) + H) ≤ j → j < η → j ∉ J →
      divE l e η D.Man ⊓ F j ≤ D.Man ⊓ F j ⊔ F (j + 1) := by
    intro j _ _ hj x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    have hx1' : E K l e ^ η • x ∈ D.Man := hx1
    have hx2' : Ezpow K l e (-j) • x ∈ Lan := hx2
    have hnj : ∀ i, -j - η ≤ i → i ≤ -j - 1 → D.filL (i + 1) = D.filL i := by
      intro i h1 h2
      by_contra hne
      have hi : i ∈ U := hU (show i ∈ D.jumps from hne)
      exact hj (Finset.mem_image.2 ⟨-j, GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.mem_shifts.2
        ⟨i, hi, -j - i, ⟨by omega, by omega⟩, by ring⟩, neg_neg j⟩)
    have hFA : ∀ i, D.filL (i + 1) = D.filL i → ∀ y,
        y ∈ (Lan ⊓ shiftE l e i (D.Mext (Rpi O K l e))) ⊔ shiftE l e 1 Lan →
        y ∈ (Lan ⊓ shiftE l e (i + 1) (D.Mext (Rpi O K l e))) ⊔ shiftE l e 1 Lan := by
      intro i h y hy
      rw [GlobalTheory.T.mem_analytic_filtration_iff_lattice_filtration_add O K l e a ι D.toPhiMod i y] at hy
      rw [GlobalTheory.T.mem_analytic_filtration_iff_lattice_filtration_add O K l e a ι D.toPhiMod (i + 1) y, h]
      exact hy
    have hchain : ∀ k : ℕ, k ≤ η → ∀ y,
        y ∈ (Lan ⊓ shiftE l e (-j - η) (D.Mext (Rpi O K l e))) ⊔ shiftE l e 1 Lan →
        y ∈ (Lan ⊓ shiftE l e (-j - η + k) (D.Mext (Rpi O K l e))) ⊔ shiftE l e 1 Lan := by
      intro k
      induction k with
      | zero => intro _ y hy; simpa using hy
      | succ k ih =>
        intro hk y hy
        have h1 := hFA (-j - η + k) (hnj _ (by omega) (by omega)) y (ih (by omega) y hy)
        rwa [show -j - (η : ℤ) + k + 1 = -j - η + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h1
    set z := Ezpow K l e (-j) • x with hz
    have hz1 : z ∈ (Lan ⊓ shiftE l e (-j - η) (D.Mext (Rpi O K l e))) ⊔ shiftE l e 1 Lan := by
      refine Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hx2', ?_⟩)
      rw [mem_shiftE, hz, smul_smul, ← Ezpow_add, show -(-j - (η : ℤ)) + -j = η by ring,
        Ezpow_natCast]
      exact hx1'
    have hz2 := hchain η le_rfl z hz1
    rw [show -j - (η : ℤ) + η = -j by ring] at hz2
    obtain ⟨w, hw, f, hf, hwf⟩ := Submodule.mem_sup.1 hz2
    obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.1 hw
    have hxz : x = Ezpow K l e j • w + Ezpow K l e j • f := by
      rw [← smul_add, hwf, hz, smul_smul, ← Ezpow_add, add_neg_cancel]
      simp [Ezpow]
    rw [hxz]
    refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨?_, ?_⟩) ?_
    · have h1 : Ezpow K l e (-(-j)) • w ∈ D.Mext (Rpi O K l e) := (mem_shiftE).1 hw2
      rwa [neg_neg] at h1
    · show Ezpow K l e (-j) • Ezpow K l e j • w ∈ Lan
      rwa [smul_smul, Ezpow_neg_mul, one_smul]
    · show Ezpow K l e (-(j + 1)) • Ezpow K l e j • f ∈ Lan
      rw [smul_smul, ← Ezpow_add, show -(j + 1) + j = -1 by ring]
      exact (mem_shiftE).1 hf
  have key := chain_aeval_mem D.EN F lam D.Man (divE l e η D.Man) (-((η : ℤ) + H)) η J (by omega) hstep
    (fun x hx => D.EN_mem_Man hx) (fun x hx => D.EN_mem_divE hx)
    (fun x hx => (mem_divE).2 (D.smul_mem_Man (pow_mem (E_mem l e _) η) hx)) hb ha hJ
  rw [hp] at key
  have hann : ∀ w ∈ D.PolEta η, Polynomial.aeval D.Lc
      (∏ n ∈ GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.shifts U η, (Polynomial.X - Polynomial.C (((n * e * l : ℤ) : K)))) w = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← aeval_intertwine D.cls D.EN D.Lc (fun _ => rfl)]
    exact (D.cls_eq_zero_iff).2 (key y hy)
  have hZ : Polynomial.aeval D.LcZ
      (∏ n ∈ GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.shifts U η, (Polynomial.X - Polynomial.C (((n * e * l : ℤ) : K)))) = 0 := by
    ext w
    have h1 := aeval_intertwine D.Zl.subtype D.LcZ D.Lc (fun _ => rfl)
      (∏ n ∈ GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.shifts U η, (Polynomial.X - Polynomial.C (((n * e * l : ℤ) : K)))) w
    simp only [Submodule.subtype_apply] at h1
    rw [LinearMap.zero_apply, Submodule.coe_zero, h1]
    exact hann _ (Submodule.mem_inf.1 w.2).1
  have hinj : Function.Injective (fun n : ℤ => ((n * e * l : ℤ) : K)) := by
    intro m n h
    have h1 : m * e * l = n * e * l := Int.cast_injective h
    exact mul_right_cancel₀ he0 (mul_right_cancel₀ hl0 h1)
  exact semisimple_of_aeval D.LcZ _ _ hinj hZ
end GlobalTheory.LcSemisimple
