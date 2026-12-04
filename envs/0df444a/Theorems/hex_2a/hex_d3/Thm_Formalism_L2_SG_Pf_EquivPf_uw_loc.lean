-- Prove2me | Theorems.hex_2a.hex_d3.Thm_Formalism_L2_SG_Pf_EquivPf_uw_loc
-- name    : Formalism.L2.SG.Pf.EquivPf.uw_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:07:56.175509+00:00
-- url     : https://prove2.me/theorems/2ad399b9-015d-5948-b4a7-22e5fcbcac89
-- title:
--   Equiv Pf: uw loc
-- statement:
--   The Equiv Pf construction uses the uw loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L172-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EquivPf.lean#L172-L191

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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

theorem Formalism.L2.SG.Pf.EquivPf.uw_loc {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ)
    (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ) (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Hpk k r) (e f : Fin r → Fin n → ℂ) (c d : Fin r → ℂ)
    (hcolE : ∀ a, Q *ᵥ Pi.single (eI k r a) 1 = c a • e a)
    (hcolF : ∀ a, Q *ᵥ Pi.single (esI k r a) 1 = d a • f a) (z : Fin n → ℂ)
    {s : Matrix (Fin n) (Fin n) ℂ} (hU : sᴴ * Formalism.REAL.Jm ε * s = Formalism.REAL.Jm ε) (he : ∀ a, s *ᵥ e a = e a)
    (hf : ∀ a, s *ᵥ f a = f a) (hz : s *ᵥ z = z) : Qi * s * Q ∈ UWset k r (Qi *ᵥ z) := by sorry
