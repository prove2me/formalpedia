-- Prove2me | solution 1 for GlobalTheory.ConjugateType.isURepOn_conjRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:26.26805+00:00
-- url     : https://prove2.me/submissions/06cf82d1-1464-42b1-a12a-2f634b33fe73

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_ConjugateType_map_star_mul
import Theorems.hex_26.hex_50.Thm_GlobalTheory_ConjugateType_map_star_one
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ConjugateType_map_star_mem_UJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ConjugateType
theorem _root_.solution {ε : Fin k → Bool} {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}
    (h : IsURepOn (UJset ε) σ) : IsURepOn (UJset ε) (conjRep σ) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨?_, fun a ha b hb => ?_⟩, fun g hg v => h3 _ (map_star_mem_UJ hg) (ConjSp.out v), fun v => ?_⟩
  · ext v
    show σ ((1 : Matrix (Fin k) (Fin k) ℂ).map star) (ConjSp.out v) = ConjSp.out v
    rw [map_star_one, h1]; rfl
  · ext v
    show σ ((a * b).map star) (ConjSp.out v) = σ (a.map star) (σ (b.map star) (ConjSp.out v))
    rw [map_star_mul, h2 _ (map_star_mem_UJ ha) _ (map_star_mem_UJ hb)]; rfl
  · have hc : Continuous fun g : Matrix (Fin k) (Fin k) ℂ => g.map star :=
      continuous_id.matrix_map continuous_star
    exact (h4 (ConjSp.out v)).comp hc.continuousOn fun g hg => map_star_mem_UJ hg
end GlobalTheory.ConjugateType
