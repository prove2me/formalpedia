-- Prove2me | Theorems.hex_18.hex_75.Thm_Formalism_L2_KerInert_Loc_resV_pow
-- name    : Formalism.L2.KerInert.Loc.resV_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:17.935128+00:00
-- url     : https://prove2.me/theorems/1875fd0c-9432-52b6-8e91-40d7699d747a
-- title:
--   Loc: res V pow
-- statement:
--   The Loc construction uses the res V pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L101-L105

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

theorem Formalism.L2.KerInert.Loc.resV_pow [Finite ι] {f : κ → ι} (hf : Function.Injective f) (a : MvPowerSeries ι R) (k : ℕ) :
    resV f (a ^ k) = resV f a ^ k := by sorry
