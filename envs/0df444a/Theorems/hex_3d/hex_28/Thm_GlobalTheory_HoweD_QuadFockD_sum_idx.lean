-- Prove2me | Theorems.hex_3d.hex_28.Thm_GlobalTheory_HoweD_QuadFockD_sum_idx
-- name    : GlobalTheory.HoweD.QuadFockD.sum_idx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:51.424133+00:00
-- url     : https://prove2.me/theorems/3d28d72a-e95e-5d69-b4a3-5a35769c54b4
-- title:
--   Quad Fock D: sum idx
-- statement:
--   The Quad Fock D construction uses the sum idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionQuadraticOperatorsFactorSignatures.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionQuadraticOperatorsFactorSignatures.lean#L91-L94

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
import Definitions.hex_5b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticQuadraticOperatorEqSumSymplecticDualStatement
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadraticStatement
import Definitions.hex_73.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionQuadraticOperatorsFactorSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory.HoweD
noncomputable section
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.QuadFockD
open GlobalTheory.RealLift.QuadFock
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ι → ℕ}

theorem GlobalTheory.HoweD.QuadFockD.sum_idx {M : Type} [AddCommMonoid M] (f : Idx P Q R S → M) :
    ∑ i, f i = ∑ w, ∑ a, ∑ b, (f ⟨w, a, b, true⟩ + f ⟨w, a, b, false⟩) := by sorry
