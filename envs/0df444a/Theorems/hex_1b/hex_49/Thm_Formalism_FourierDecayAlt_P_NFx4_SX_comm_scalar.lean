-- Prove2me | Theorems.hex_1b.hex_49.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_scalar
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.comm_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:48:08.741328+00:00
-- url     : https://prove2.me/theorems/1b498994-a4c6-53c5-9327-381be87677e5
-- title:
--   SX: comm scalar
-- statement:
--   The SX construction uses the comm scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2286-L2324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2286-L2324

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.comm_scalar (hP : P.OK) {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
    {ρ τl τj : M.Ty P} (hτl : M.Up P l ρ τl) (hτj : M.Up P j ρ τj) :
    ∃ c : ℂ, c ≠ 0 ∧
      M.xEx P {l} ρ (-(M.rho P ρ j : ℂ)) * M.xEx P {j} τl (-(M.rho P ρ l : ℂ)) = 0 ∧
      M.xEx P {j} ρ (-(M.rho P ρ l : ℂ)) * M.xEx P {l} τj (-(M.rho P ρ j : ℂ)) = 0 ∧
      M.xEx P {l} ρ (-(M.rho P ρ l : ℂ)) * M.xEx P {j} τl (-(M.rho P ρ j : ℂ)) =
        c * -((M.rho P ρ j - M.rho P ρ l - 1 : ℝ) : ℂ) ∧
      M.xEx P {j} ρ (-(M.rho P ρ j : ℂ)) * M.xEx P {l} τj (-(M.rho P ρ l : ℂ)) =
        c * -((M.rho P ρ j - M.rho P ρ l + 1 : ℝ) : ℂ) := by sorry
