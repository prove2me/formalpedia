-- Prove2me | solution 1 for PositivityTheory.HtPt.Farsharp.exists_supN_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:57:01.215166+00:00
-- url     : https://prove2.me/submissions/bb9ec6c7-bd76-47ae-94f6-3d8a2f360384

import Mathlib
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
import Theorems.hex_12.hex_f3.Thm_PositivityTheory_HtPt_Farsharp_norm_le_of_mem_span
import Theorems.hex_cb.hex_ba.Thm_PositivityTheory_HtPt_Farsharp_le_supN
import Theorems.hex_78.hex_c5.Thm_PositivityTheory_HtPt_Farsharp_supN_le
import Theorems.hex_8d.hex_a3.Thm_PositivityTheory_HtPt_Farsharp_supN_nonneg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_6c.Thm_GlobalTheory_GroupLikeDerivation_norm_le_of_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra WithConv GlobalTheory.GroupLikeDerivation
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] (hO : ∀ o : O, ‖algebraMap O C o‖ ≤ 1)
  {M : Type} [AddCommGroup M] [Module O M]
include hO
namespace PositivityTheory.HtPt.Farsharp
theorem _root_.solution [Module.Finite O M] [Coalgebra O M]
    [IsCocomm O M] {y : WithConv (M →ₗ[O] C)} (hy : IsIntegral O y) :
    ∃ K : ℝ, ∀ k : ℕ, supN (y ^ k) ≤ K := by
  obtain ⟨s, hs⟩ := hy.fg_adjoin_singleton
  refine ⟨∑ f ∈ s, supN f, fun k => supN_le fun m => ?_⟩
  have hk : y ^ k ∈ Submodule.span O (s : Set (WithConv (M →ₗ[O] C))) := by
    rw [hs]
    exact pow_mem (Algebra.self_mem_adjoin_singleton _ y) k
  let ev : WithConv (M →ₗ[O] C) →ₗ[O] C :=
    { toFun := fun f => f.ofConv m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact norm_le_of_mem_span hO ev (Finset.sum_nonneg fun _ _ => supN_nonneg _)
    (fun f hf => (le_supN hO f m).trans
      (Finset.single_le_sum (f := fun f => supN f) (fun _ _ => supN_nonneg _) hf)) hk
end PositivityTheory.HtPt.Farsharp
