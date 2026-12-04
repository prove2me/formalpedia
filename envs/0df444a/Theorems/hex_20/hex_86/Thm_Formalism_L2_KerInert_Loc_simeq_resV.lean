-- Prove2me | Theorems.hex_20.hex_86.Thm_Formalism_L2_KerInert_Loc_simeq_resV
-- name    : Formalism.L2.KerInert.Loc.simeq_resV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:17:23.297732+00:00
-- url     : https://prove2.me/theorems/20868f7f-21a9-5a5e-a65b-5fc18992aa47
-- title:
--   Loc: simeq res V
-- statement:
--   The Loc construction uses the simeq res V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L258-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L258-L263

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

theorem Formalism.L2.KerInert.Loc.simeq_resV {ι κ : Type} [Finite ι] [Finite κ] {f : κ → ι} (hf : Function.Injective f)
    {a b : MvPowerSeries ι (K0 p)} (h : Simeq p a b) : Simeq p (resV f a) (resV f b) := by sorry
