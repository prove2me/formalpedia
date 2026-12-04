-- Prove2me | Theorems.hex_3f.hex_3f.Thm_Formalism_L2_KerInert_Loc_resV_map
-- name    : Formalism.L2.KerInert.Loc.resV_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:11.790693+00:00
-- url     : https://prove2.me/theorems/3f3f1719-6c17-5e1d-bdd9-4a8406640335
-- title:
--   Loc: res V map
-- statement:
--   The Loc construction uses the res V map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L127-L130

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

theorem Formalism.L2.KerInert.Loc.resV_map {S : Type} [CommRing S] (f : κ → ι) (φ : R →+* S) (a : MvPowerSeries ι R) :
    resV f (MvPowerSeries.map φ a) = MvPowerSeries.map φ (resV f a) := by sorry
