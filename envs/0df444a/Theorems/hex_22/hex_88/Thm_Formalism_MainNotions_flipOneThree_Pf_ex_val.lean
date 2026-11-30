-- Prove2me | Theorems.hex_22.hex_88.Thm_Formalism_MainNotions_flipOneThree_Pf_ex_val
-- name    : Formalism.MainNotions.flipOneThree.Pf.ex_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:20.772653+00:00
-- url     : https://prove2.me/theorems/22882a9d-72df-568d-9425-5b18b790504b
-- title:
--   Pf: ex val
-- statement:
--   The Pf construction uses the ex val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L12-L14

import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT
import Definitions.hex_39.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightLatticeComparison
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.ex_val {n' : ℕ} {TT : Finset (Fin n')} (f : TT → ℕ) (s : TT) : ex f s.val = f s := by sorry
