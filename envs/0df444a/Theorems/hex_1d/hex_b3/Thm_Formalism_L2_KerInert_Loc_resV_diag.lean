-- Prove2me | Theorems.hex_1d.hex_b3.Thm_Formalism_L2_KerInert_Loc_resV_diag
-- name    : Formalism.L2.KerInert.Loc.resV_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:11:21.8267+00:00
-- url     : https://prove2.me/theorems/1db3848d-b170-52b8-8e4c-b1c0ccae440d
-- title:
--   Loc: res V diag
-- statement:
--   The Loc construction uses the res V diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L201-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L201-L212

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

theorem Formalism.L2.KerInert.Loc.resV_diag [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f) (L : PowerSeries R)
    (hL : PowerSeries.constantCoeff L = 0) (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.subst (fun i => PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries ι R) L) g) =
      MvPowerSeries.subst (fun k => PowerSeries.subst (MvPowerSeries.X k : MvPowerSeries κ R) L) (resV f g) := by sorry
