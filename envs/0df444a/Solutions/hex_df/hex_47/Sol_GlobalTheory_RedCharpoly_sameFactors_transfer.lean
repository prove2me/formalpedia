-- Prove2me | solution 1 for GlobalTheory.RedCharpoly.sameFactors_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:38.189126+00:00
-- url     : https://prove2.me/submissions/a26f3f55-3c9d-4903-8122-da1e052f82d6

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_f2.hex_7e.Thm_GlobalTheory_RedCharpoly_exists_subquot
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly
variable {A B M M₁ : Type} [Ring A] [Ring B] [AddCommGroup M] [Module A M] [AddCommGroup M₁] [Module B M₁]
variable {N N₁ : Type} [AddCommGroup N] [Module A N] [AddCommGroup N₁] [Module B N₁]
namespace GlobalTheory.RedCharpoly
theorem _root_.solution (e : M ≃+ M₁) (e' : N ≃+ N₁)
    (h1 : ∀ a : A, ∃ b : B, (∀ x, e (a • x) = b • e x) ∧ ∀ x, e' (a • x) = b • e' x)
    (h2 : ∀ b : B, ∃ a : A, (∀ x, e (a • x) = b • e x) ∧ ∀ x, e' (a • x) = b • e' x)
    (h : SameFactors A M N) : SameFactors B M₁ N₁ := by
  obtain ⟨s, t, s0, s1, t0, t1, c, hc⟩ := h
  let o := subIso e (fun a => (h1 a).imp fun _ h => h.1) (fun a => (h2 a).imp fun _ h => h.1)
  let o' := subIso e' (fun a => (h1 a).imp fun _ h => h.2) (fun a => (h2 a).imp fun _ h => h.2)
  let s' : CompositionSeries (Submodule B M₁) :=
    { length := s.length
      toFun := fun i => o (s i)
      step := fun i => (apply_covBy_apply_iff o).mpr (s.step i) }
  let t' : CompositionSeries (Submodule B N₁) :=
    { length := t.length
      toFun := fun i => o' (t i)
      step := fun i => (apply_covBy_apply_iff o').mpr (t.step i) }
  refine ⟨s', t', ?_, ?_, ?_, ?_, c, fun i => ?_⟩
  · change o s.head = ⊥
    rw [s0, map_bot]
  · change o s.last = ⊤
    rw [s1, map_top]
  · change o' t.head = ⊥
    rw [t0, map_bot]
  · change o' t.last = ⊤
    rw [t1, map_top]
  · obtain ⟨g⟩ := hc i
    obtain ⟨f, hf⟩ := exists_subquot e (s i.succ) (s i.castSucc) (o (s i.succ)) (o (s i.castSucc))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    obtain ⟨f', hf'⟩ := exists_subquot e' (t (c i).succ) (t (c i).castSucc) (o' (t (c i).succ))
      (o' (t (c i).castSucc)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    refine ⟨{ (f.symm.trans g.toAddEquiv).trans f' with map_smul' := fun b y => ?_ }⟩
    obtain ⟨a, ha, ha'⟩ := h2 b
    obtain ⟨z, rfl⟩ := f.surjective y
    change f' (g (f.symm (b • f z))) = b • f' (g (f.symm (f z)))
    rw [← hf a b ha, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_smul, hf' a b ha']
end GlobalTheory.RedCharpoly
