-- Prove2me | solution 1 for GlobalTheory.exists_eigAt_inf_range_ne_bot_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:49.246124+00:00
-- url     : https://prove2.me/submissions/e0cdb8c1-4ea9-453e-8937-87e0661ae69a

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepEigAtOfAnyFamily
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Theorems.hex_ef.hex_f9.Thm_GlobalTheory_map_mem_eigAt_of_semilinear
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_62.hex_cf.Thm_Formalism_L2_Col_eigAt_le_comap
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply
import Theorems.hex_8f.hex_f9.Thm_GlobalTheory_iSupIndep_eigAt_of_any_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module ℂ W] (σ : K →+* ℂ) (j : V →ₛₗ[σ] W) (op : I → Module.End K V) (T : I → Module.End ℂ W) (e : Module.End K V) (x : I → ℂ) (w : W), (∀ i v, T i (j v) = j (op i v)) → PairComm op → SplitOver op → (∀ i, Commute (op i) e) → w ∈ Submodule.span ℂ (j '' (LinearMap.range e : Set V)) → w ≠ 0 → (∀ i, T i w = x i • w) → ∃ y : I → K, (∀ i, σ (y i) = x i) ∧ eigAt op y ⊓ LinearMap.range e ≠ ⊥ := by
  intro K V W I _ _ _ _ _ _ σ j op T e x w hT hc hs he hw hw0 hx
  by_contra hno
  push Not at hno
  have hall : ∀ v : V, j (e v) ∈ ⨆ (z : I → ℂ) (_ : z ≠ x), eigAt T z := by
    intro v
    have hv : v ∈ ⨆ y, eigAt op y := by
      rw [iSup_eigAt_eq_top hc hs]; exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem y v hv =>
      have hev : e v ∈ eigAt op y := eigAt_le_comap he y hv
      by_cases hy : ∀ i, σ (y i) = x i
      · have h0 : e v ∈ eigAt op y ⊓ LinearMap.range e := ⟨hev, ⟨v, rfl⟩⟩
        rw [hno y hy, Submodule.mem_bot] at h0
        rw [h0, map_zero]
        exact Submodule.zero_mem _
      · have hne : (fun i => σ (y i)) ≠ x := fun h => hy fun i => congrFun h i
        exact le_iSup₂_of_le (f := fun (z : I → ℂ) (_ : z ≠ x) => eigAt T z) _ hne le_rfl
          (map_mem_eigAt_of_semilinear σ j op T hT y _ hev)
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  have hw' : w ∈ ⨆ (z : I → ℂ) (_ : z ≠ x), eigAt T z := by
    refine Submodule.span_le.2 ?_ hw
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact hall v
  have hd := iSupIndep_eigAt_of_any_family ℂ W I T x
  exact hw0 ((Submodule.mem_bot ℂ).1 (hd.le_bot ⟨mem_eigAt_of_forall_apply hx, hw'⟩))
end GlobalTheory
