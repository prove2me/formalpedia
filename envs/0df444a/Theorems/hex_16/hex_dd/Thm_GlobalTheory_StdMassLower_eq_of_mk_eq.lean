-- Prove2me | Theorems.hex_16.hex_dd.Thm_GlobalTheory_StdMassLower_eq_of_mk_eq
-- name    : GlobalTheory.StdMassLower.eq_of_mk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:31:39.239567+00:00
-- url     : https://prove2.me/theorems/16dd5376-99a1-5f70-95a1-a0a8b1a1b223
-- title:
--   Std Mass Lower: eq of mk eq
-- statement:
--   The Std Mass Lower construction uses the eq of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNormLtOne.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNormLtOne.lean#L30-L45

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.BlockSizes
open GlobalTheory GlobalTheory.StdMassLower
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.StdMassLower.eq_of_mk_eq (x y : 𝓞 E) (hx : ∀ φ : E →+* ℂ, ‖φ (x : E)‖ ≤ 1) (hy : ∀ φ : E →+* ℂ, ‖φ (y : E)‖ ≤ 1)
    (h : Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 E)}) x = Ideal.Quotient.mk _ y) : x = y := by sorry
