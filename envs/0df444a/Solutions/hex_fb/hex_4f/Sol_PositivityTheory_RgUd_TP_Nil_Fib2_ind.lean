-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib2.ind
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:23.568016+00:00
-- url     : https://prove2.me/submissions/36473b70-9f6b-4b36-91f5-1c01a9027853

import Definitions.hex_8a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_LcIndicator
import Definitions.hex_1a.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiCosets
import Definitions.hex_9f.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ValLeOneOfNabsLt
import Definitions.hex_c0.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_ExistsLiftOfLatticeAverage
import Theorems.hex_91.hex_94.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_agree
import Theorems.hex_24.hex_f7.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_good_tr
import Theorems.hex_5e.hex_1e.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_lift_ex
import Theorems.hex_99.hex_ed.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_cosets
import Theorems.hex_0d.hex_0d.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_tr
import Theorems.hex_95.hex_56.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_tr_OO
import Theorems.hex_a8.hex_ed.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_tr_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
theorem solution (hZ : CR Z) {ζ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (hg : Good Z ζ) {L M : AddSubgroup (Matrix (Fin n) (Fin n) k)}
    (hL : IsLat Z L) (hM : IsLat Z M) (hML : M ≤ L) {h : Sp k n → ℂ} (hh : h ∈ supportedIn (UU : Set (Sp k n)))
    {fL fM : Sp k n → ℂ} (hfL : fL ∈ supportedIn (UU : Set (Sp k n))) (hfM : fM ∈ supportedIn (UU : Set (Sp k n)))
    (eL : ∀ p ∈ OO Z, fL p = psi Z (L : Set (Matrix (Fin n) (Fin n) k)) h p)
    (eM : ∀ p ∈ OO Z, fM p = psi Z (M : Set (Matrix (Fin n) (Fin n) k)) h p) :
    ζ fL = (M.relIndex L : ℂ) * ζ fM := by
  obtain ⟨D, hcard, hDL, hpsi⟩ := psi_cosets hL hM hML
  have hlift : ∀ d ∈ D, ∃ f ∈ supportedIn (UU : Set (Sp k n)), ∀ p ∈ OO Z,
      f p = psi Z ((fun a => a + d) '' (M : Set (Matrix (Fin n) (Fin n) k))) h p :=
    fun d hd => lift_ex hZ hM (hL.sub (hDL d hd)) hh
  choose! F hFmem hFeq using hlift
  have hsum : ζ fL = ζ (∑ d ∈ D, F d) := by
    refine agree hg.2 hfL (Submodule.sum_mem _ fun d hd => hFmem d hd) ?_
    intro p hp
    rw [eL p hp, hpsi h, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun d hd => (hFeq d hd p hp).symm
  have hterm : ∀ d ∈ D, ζ (F d) = ζ fM := by
    intro d hd
    have hcZ : d ∈ Z := hL.sub (hDL d hd)
    have e1 : ∀ p, psi Z (M : Set (Matrix (Fin n) (Fin n) k)) h p =
        psi Z ((fun a => a + d) '' (M : Set (Matrix (Fin n) (Fin n) k))) h (tr d p) := by
      intro p
      have key := congrFun (psi_tr hZ ((fun a => a + d) '' (M : Set (Matrix (Fin n) (Fin n) k))) h hcZ) p
      rw [key, Set.image_image]
      simp only [add_sub_cancel_right, Set.image_id']
    have e2 : ζ fM = ζ (fun p => F d (tr d p)) := by
      refine agree hg.2 hfM (tr_mem (hFmem d hd) d) ?_
      intro p hp
      rw [eM p hp, hFeq d hd _ (tr_OO hZ hcZ hp), e1]
    rw [e2, good_tr hg hcZ (hFmem d hd)]
  rw [hsum, map_sum, Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
