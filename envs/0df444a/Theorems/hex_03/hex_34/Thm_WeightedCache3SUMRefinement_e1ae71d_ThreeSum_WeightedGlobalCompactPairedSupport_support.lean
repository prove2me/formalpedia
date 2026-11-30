-- Prove2me | Theorems.hex_03.hex_34.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalCompactPairedSupport_support
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCompactPairedSupport.support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T12:19:29.592148+00:00
-- url     : https://prove2.me/theorems/0334b98c-b1b1-4d2c-a6e0-9faeeeedde80
-- title:
--   support
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryCompactPairedSupport.lean#L41-L87
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryCompactPairedSupport.lean#L41-L87

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_e9.hex_59.Def_Submission_ThreeSum_LightOriginalSurvivors
import Definitions.hex_47.hex_ef.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryPairedSelectedChain
import Definitions.hex_63.hex_2b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryNativePairMoments
import Definitions.hex_7a.hex_7d.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryCompactPairedSupport
import Theorems.hex_a9.hex_9d.Thm_ThreeSum_LightOriginalSurvivors_index_lt

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCompactPairedSupport
open LightOriginalSurvivors LightOriginalCollisionCleanup LightOriginalBucketFilter
open TernaryPairedSupportConcrete TernaryPairedPotential
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCompactPairedSupport.support {F W G : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] [Fintype G] [DecidableEq W]
    {nB nC J K total : ℕ} (keysB keysC : ℕ → ℕ) (B C : ℕ → ℤ)
    (L : Fin nB → Fin J → ℤ) (R : Fin nC → Fin J → ℤ)
    (H : (Fin J → F) →ₗ[F] W) (P : G → Type*) [∀ g, Fintype (P g)]
    (left : ∀ g, P g → Fin (indices keysB nB).length)
    (right : ∀ g, P g → Fin (indices keysC nC).length)
    (root : G → W)
    (hhashB : ∀ a b : Fin nB,
      H (fun j => (L a j : F)) = H (fun j => (L b j : F)) → keysB a.val = keysB b.val)
    (hhashC : ∀ a b : Fin nC,
      H (fun j => (R a j : F)) = H (fun j => (R b j : F)) → keysC a.val = keysC b.val)
    (hroot : ∀ g a,
      H ((fun j => (L ⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩ j : F))+
         (fun j => (R ⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩ j : F))) = root g)
    (hraw : ∀ g a b,
      (fun j => (L ⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩ j : F))+
        (fun j => (R ⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩ j : F)) =
      (fun j => (L ⟨index keysB nB (left g b).val,index_lt (left g b).isLt⟩ j : F))+
        (fun j => (R ⟨index keysC nC (right g b).val,index_lt (right g b).isLt⟩ j : F)) →
      C (index keysC nC (right g a).val)-B (index keysB nB (left g a).val) =
      C (index keysC nC (right g b).val)-B (index keysB nB (left g b).val))
    (hpotential : (∑ g : G, ∑ e : Fin K → P g,
      rowWeight (tupleMatrix
        (fun a => L ⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩)
        (fun a => R ⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩) e)) ≤ total)
    (hzero : total = 0) :
    ∀ g, (TernaryPairedSupport.physicalSupport (fun a : P g =>
      C (index keysC nC (right g a).val)-B (index keysB nB (left g a).val))).card ≤
        2*Fintype.card F^K := by sorry
