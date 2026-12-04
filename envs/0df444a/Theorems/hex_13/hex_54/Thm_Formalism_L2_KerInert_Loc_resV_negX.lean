-- Prove2me | Theorems.hex_13.hex_54.Thm_Formalism_L2_KerInert_Loc_resV_negX
-- name    : Formalism.L2.KerInert.Loc.resV_negX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:07:47.965582+00:00
-- url     : https://prove2.me/theorems/135472ae-8690-5836-a493-f8b32585b0bc
-- title:
--   Loc: res V neg X
-- statement:
--   The Loc construction uses the res V neg X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L218-L223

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

theorem Formalism.L2.KerInert.Loc.resV_negX [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f) (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.subst (fun i => -(MvPowerSeries.X i : MvPowerSeries ι R)) g) =
      MvPowerSeries.subst (fun k => -(MvPowerSeries.X k : MvPowerSeries κ R)) (resV f g) := by sorry
