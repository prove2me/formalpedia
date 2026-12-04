-- Prove2me | Theorems.hex_42.hex_50.Thm_Formalism_L2_SG_Pf_EquivPf_psiR_fix_left
-- name    : Formalism.L2.SG.Pf.EquivPf.psiR_fix_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:57:27.185051+00:00
-- url     : https://prove2.me/theorems/42502974-6ae3-598e-b389-1244dddc1026
-- title:
--   Equiv Pf: psi R fix left
-- statement:
--   The Equiv Pf construction uses the psi R fix left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L193-L206

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.EquivPf
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.EquivPf.psiR_fix_left {n : ℕ} (ε : Fin n → Bool) (gg : ℕ) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ)
    {H Y : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε) (hf : ∀ a, H *ᵥ f a = f a) :
    psiR ε gg e f z (H * Y) = psiR ε gg e f z Y := by sorry
