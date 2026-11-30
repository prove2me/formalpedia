-- Prove2me | Theorems.hex_3c.hex_fc.Thm_GlobalTheory_Glue_isAlgZp_map_of_algebraic
-- name    : GlobalTheory.Glue.isAlgZp_map_of_algebraic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:16.66132+00:00
-- url     : https://prove2.me/theorems/3cfccc4b-82d8-5127-8e2f-92f402d4221b
-- title:
--   Glue: is Alg Zp map of algebraic
-- statement:
--   The Glue construction uses the is Alg Zp map of algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgZpMapOfAlgebraic.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgZpMapOfAlgebraic.lean#L14-L23

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_78.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringPullbackIntegralElementsStatement
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOverPrimeStatement
import Definitions.hex_cd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgebraicNumberCongrModPrimePowStatement
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureAutomorphismRestrictingLocalStatement
import Definitions.hex_7e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalAutFixingTowerParamOfStabilizesStatement
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.Glue

theorem GlobalTheory.Glue.isAlgZp_map_of_algebraic : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl] (j : Ω →+* Ωl) (x : Ω), IsAlgZp p (j x) := by sorry
