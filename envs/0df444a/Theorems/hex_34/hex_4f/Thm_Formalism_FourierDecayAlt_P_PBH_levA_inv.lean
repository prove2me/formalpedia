-- Prove2me | Theorems.hex_34.hex_4f.Thm_Formalism_FourierDecayAlt_P_PBH_levA_inv
-- name    : Formalism.FourierDecayAlt.P.PBH.levA_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:49:54.684916+00:00
-- url     : https://prove2.me/theorems/344fd504-b088-58c8-9591-56a27108fa31
-- title:
--   PBH: lev A inv
-- statement:
--   The PBH construction uses the lev A inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevAInv.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevAInv.lean#L22-L24

import Definitions.hex_a3.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
import Definitions.hex_06.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevAInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.levA_inv (ρ : ℕ) {h : B.Mat k ρ} (hh : IsUnit h.det) :
    (D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ h))⁻¹ = D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ h⁻¹) := by sorry
