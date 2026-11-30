-- Prove2me | solution 1 for GlobalTheory.Harm.exists_linearIndependent_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:12:54.911724+00:00
-- url     : https://prove2.me/submissions/3250d0d8-be83-42eb-ac6c-988af629652c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]
namespace GlobalTheory.Harm
theorem _root_.solution {m : ℕ} (hm : m ≤ finrank K V) (v : Fin m → V) :
    ∃ w : Fin m → V, LinearIndependent K w ∧
      ∀ b, v b ∈ Submodule.span K (w '' Set.Iic b) := by
  induction m with
  | zero => exact ⟨v, linearIndependent_empty_type, fun b => b.elim0⟩
  | succ m ih =>
    obtain ⟨w, hw, hvw⟩ := ih (by omega) (Fin.init v)
    have key : ∃ x, LinearIndependent K (Fin.snoc w x : Fin (m + 1) → V) ∧
        v (Fin.last m) ∈ Submodule.span K (Set.range (Fin.snoc w x : Fin (m + 1) → V)) := by
      by_cases hx : v (Fin.last m) ∈ Submodule.span K (Set.range w)
      · obtain ⟨x, hx'⟩ := exists_linearIndependent_snoc_of_lt_finrank hw (by omega)
        refine ⟨x, hx', Submodule.span_mono ?_ hx⟩
        rintro _ ⟨a, rfl⟩
        exact ⟨a.castSucc, by simp⟩
      · exact ⟨_, hw.finSnoc hx, Submodule.subset_span ⟨Fin.last m, by simp⟩⟩
    obtain ⟨x, hx, hvx⟩ := key
    refine ⟨_, hx, fun b => ?_⟩
    induction b using Fin.lastCases with
    | last => simpa [← Fin.top_eq_last] using hvx
    | cast b =>
      refine Submodule.span_mono ?_ (hvw b)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a.castSucc, by simpa using ha, by simp⟩
end GlobalTheory.Harm
