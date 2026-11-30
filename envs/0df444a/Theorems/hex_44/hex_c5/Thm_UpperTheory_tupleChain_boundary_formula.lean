-- Prove2me | Theorems.hex_44.hex_c5.Thm_UpperTheory_tupleChain_boundary_formula
-- name    : UpperTheory.tupleChain_boundary_formula
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:00.694005+00:00
-- url     : https://prove2.me/theorems/44c5851a-7f95-57e2-aae9-c4f62c2bc7cf
-- title:
--   Upper Theory: tuple Chain boundary formula
-- statement:
--   The Upper Theory construction uses the tuple Chain boundary formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TupleChainBoundaryFormula.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TupleChainBoundaryFormula.lean#L17-L21

import Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Definitions.hex_86.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TupleChainBoundaryFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.ZK UpperTheory.V.ZK.PM

theorem UpperTheory.tupleChain_boundary_formula :
    ∀ (A : Type) [CommRing A] (G : Type) [Group G] (m : ℕ) (z : Ch A G (m + 2)), bd A G m (pr A G (m + 1) z) = pr A G m (PM.hbd A G (m + 1) z) := by sorry
