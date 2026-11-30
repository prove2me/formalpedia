-- Prove2me | solution 1 for P2M_GlobalTheory_DetEqv_Transl_tens_mem__e47de453bd8a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:33.97791+00:00
-- url     : https://prove2.me/submissions/96cd27b1-6ab2-4355-9e8f-bcb2c19aa874

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_DetEqv_Transl_mem_SB_of_compact
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
omit [AddCommGroup A]
namespace GlobalTheory.DetEqv.Transl
theorem _root_.solution {φ : A → ℂ} (hφ : φ ∈ SB A) {f : Z → ℂ} (hf : f ∈ SB Z) :
    (fun y : A × Z => f y.2 * φ y.1) ∈ SB (A × Z) := by
  refine mem_SB_of_compact ((hf.1.comp_continuous continuous_snd).mul (hφ.1.comp_continuous continuous_fst))
    (hφ.2.prod hf.2) fun z hz => ?_
  rcases not_and_or.mp (Set.mem_prod.not.mp hz) with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
end GlobalTheory.DetEqv.Transl
