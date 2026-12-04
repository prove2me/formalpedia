-- Prove2me | Theorems.hex_31.hex_52.Thm_Formalism_L2_SG_monomialWeightModel_low_R_mono
-- name    : Formalism.L2.SG.monomialWeightModel.low_R_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:59:10.728017+00:00
-- url     : https://prove2.me/theorems/3152f3b7-bb8b-5c78-8ef6-ead08262d1e4
-- title:
--   monomial Weight Model: low R mono
-- statement:
--   The monomial Weight Model construction uses the low R mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelThird.lean#L63-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelThird.lean#L63-L93

import Definitions.hex_8c.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HermitianMatrixIdentities
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.monomialWeightModel
open Formalism.MainNotions.BigCellDensity Formalism.FourierDecayAlt.P.Dx2.Rad
variable {r : ℕ} (pN : Formalism.MainNotions.S.Point ℂ (r + 1))
local notation "W" => wPt pN
variable (d : Fin (r + 1) → ℂ)

theorem Formalism.L2.SG.monomialWeightModel.low_R_mono (hd : ∀ a, d a ≠ 0) (x' : Formalism.FourierDecayAlt.C2.Lstidx W → ℂ) :
    low W (Rm pN d x') * Formalism.FourierDecayAlt.C2.monoP W d = Formalism.FourierDecayAlt.C2.monoP W d * (low W x')ᴴ := by sorry
