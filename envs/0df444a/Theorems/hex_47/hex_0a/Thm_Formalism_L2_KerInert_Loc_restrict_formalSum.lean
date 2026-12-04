-- Prove2me | Theorems.hex_47.hex_0a.Thm_Formalism_L2_KerInert_Loc_restrict_formalSum
-- name    : Formalism.L2.KerInert.Loc.restrict_formalSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:12:19.75464+00:00
-- url     : https://prove2.me/theorems/470a697c-af9c-5374-a1b5-513d74dc36b8
-- title:
--   Loc: restrict formal Sum
-- statement:
--   The Loc construction uses the restrict formal Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L269-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L269-L276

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
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.Loc.restrict_formalSum {ι κ : Type} [Finite ι] {f : κ → ι} (hf : Function.Injective f) (be : MvPowerSeries (Fin 2) (K0 p))
    {x y : MvPowerSeries ι (K0 p)} (hx : MvPowerSeries.constantCoeff x = 0)
    (hy : MvPowerSeries.constantCoeff y = 0) :
    resV f (sub2 p be x y) = sub2 p be (resV f x) (resV f y) := by sorry
