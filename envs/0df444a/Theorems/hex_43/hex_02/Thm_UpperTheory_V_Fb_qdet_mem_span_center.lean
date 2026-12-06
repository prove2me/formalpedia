-- Prove2me | Theorems.hex_43.hex_02.Thm_UpperTheory_V_Fb_qdet_mem_span_center
-- name    : UpperTheory.V.Fb.qdet_mem_span_center
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:47.199692+00:00
-- url     : https://prove2.me/theorems/4302c113-94ee-5374-962c-2d94b1e7f2e1
-- title:
--   Fb: qdet mem span center
-- statement:
--   The Fb construction uses the qdet mem span center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean#L103-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/MultiCentre.lean#L103-L132

import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Definitions.hex_a9.hex_92.Def_Development_AutomorphicArithmetic_DivisorFrames_GelfandElementMemAdjoinCapelliCoeffs
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable {A ι : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem UpperTheory.V.Fb.qdet_mem_span_center [Algebra ℝ A] [IsScalarTower ℝ ℂ A] {B : Type} [Ring B] [Algebra ℝ B]
    (X : ι → Fin n → Fin n → B) (hX : ∀ i, GlRel (X i))
    (hc : ∀ i j, i ≠ j → ∀ a b c d, Commute (X i a b) (X j c d))
    (htop : Algebra.adjoin ℝ {x | ∃ i a b, x = X i a b} = ⊤) (ρ : B →ₐ[ℝ] A) (i : ι) (u : ℂ) :
    qdet (fun a b => ρ (X i a b)) u ∈ Submodule.span ℂ (ρ '' (Subalgebra.center ℝ B : Set B)) := by sorry
