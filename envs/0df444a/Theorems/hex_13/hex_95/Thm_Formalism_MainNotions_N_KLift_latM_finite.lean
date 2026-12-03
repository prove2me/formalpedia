-- Prove2me | Theorems.hex_13.hex_95.Thm_Formalism_MainNotions_N_KLift_latM_finite
-- name    : Formalism.MainNotions.N.KLift.latM_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:18.230462+00:00
-- url     : https://prove2.me/theorems/13953ddd-db92-59e6-8c17-2d270c020997
-- title:
--   KLift: lat M finite
-- statement:
--   The KLift construction uses the lat M finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L912-L914
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L912-L914

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module

theorem Formalism.MainNotions.N.KLift.latM_finite (O : Type) [CommRing O] {R : Type} [Ring R] (n : Type) [Fintype n] [DecidableEq n]
    (ρ : R →+* Matrix n n O) : Module.Finite O (Formalism.RepresentationBoundsCohomology.SF.LatM O O n ρ) := by sorry
