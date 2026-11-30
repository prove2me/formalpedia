-- Prove2me | Theorems.hex_35.hex_9f.Thm_GlobalTheory_LimCocycle_isCompact_of_fg
-- name    : GlobalTheory.LimCocycle.isCompact_of_fg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:30.958597+00:00
-- url     : https://prove2.me/theorems/359f99d2-eebf-50d2-abab-a848c7fcc31b
-- title:
--   Lim Cocycle: is Compact of fg
-- statement:
--   The Lim Cocycle construction uses the is Compact of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLimitCocycleOfCompatibleModPow.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLimitCocycleOfCompatibleModPow.lean#L23-L51

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_67.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitCocycleOfCompatibleModPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Filter Topology Pointwise
open GlobalTheory GlobalTheory.LimCocycle

theorem GlobalTheory.LimCocycle.isCompact_of_fg {O LL V : Type} [CommRing O] [Field LL] [Algebra O LL] [TopologicalSpace LL]
    [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul LL V]
    (hc : IsCompact (Set.range (algebraMap O LL))) (T : Submodule O V) (hT : T.FG) :
    IsCompact (T : Set V) := by sorry
