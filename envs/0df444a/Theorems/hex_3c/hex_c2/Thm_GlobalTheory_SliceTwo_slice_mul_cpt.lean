-- Prove2me | Theorems.hex_3c.hex_c2.Thm_GlobalTheory_SliceTwo_slice_mul_cpt
-- name    : GlobalTheory.SliceTwo.slice_mul_cpt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:36:45.268125+00:00
-- url     : https://prove2.me/theorems/3cc2ba24-2325-5d00-8d8b-e6ae0f11ce0e
-- title:
--   Slice Two: slice mul cpt
-- statement:
--   The Slice Two construction uses the slice mul cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L113-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlkGLOneCorner.lean#L113-L128

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.SliceTwo.slice_mul_cpt [MeasurableSpace (BlockIx a r → Ad E)] (μ : Measure (BlockIx a r → Ad E))
    (𝓕 : Set (BlockIx a r → Ad E)) (hr : r ≤ a) (φ : GA E a → ℂ) (m₁ : GA E r) (t : GL (Fin a) (Af E))
    (κ : Kinf E a) (g : GA E (a - r)) (k : Kinf E (a - r)) :
    slice E μ 𝓕 hr φ m₁ t κ (g * infGL E (a - r) (Unitary.toUnits k)) =
      ∫ x in 𝓕, φ (unip x * ((blkGL hr (m₁, g) * finGL E a t * infGL E a (Unitary.toUnits κ)) *
        infGL E a (Unitary.toUnits (κ⁻¹ * blkK hr k * κ)))) ∂μ := by sorry
