-- Prove2me | Theorems.hex_27.hex_4d.Thm_Formalism_L2_KerInert_Loc_hasSubst_negX
-- name    : Formalism.L2.KerInert.Loc.hasSubst_negX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:07:38.622209+00:00
-- url     : https://prove2.me/theorems/274d843a-0ffb-5ce2-8d97-a236a3ba06af
-- title:
--   Loc: has Subst neg X
-- statement:
--   The Loc construction uses the has Subst neg X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L214-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L214-L216

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]

theorem Formalism.L2.KerInert.Loc.hasSubst_negX [Finite ι] :
    MvPowerSeries.HasSubst (fun i : ι => -(MvPowerSeries.X i : MvPowerSeries ι R)) := by sorry
