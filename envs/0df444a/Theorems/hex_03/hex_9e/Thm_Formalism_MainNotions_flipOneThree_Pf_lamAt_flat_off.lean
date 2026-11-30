-- Prove2me | Theorems.hex_03.hex_9e.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_flat_off
-- name    : Formalism.MainNotions.flipOneThree.Pf.lamAt_flat_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:47.03266+00:00
-- url     : https://prove2.me/theorems/039e2199-1556-49f7-9750-fa02337599d3
-- title:
--   Pf: lam At flat off
-- statement:
--   The Pf construction uses the lam At flat off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L39-L43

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

theorem Formalism.MainNotions.flipOneThree.Pf.lamAt_flat_off {n' : ℕ} (m : ℕ) {TT : Finset (Fin n')} (al be : TT → ℕ) (s : Fin n') (hs : s ∉ TT) :
    lamAt (flatW m al be) s = 0 := by sorry
