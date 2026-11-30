-- Prove2me | Theorems.hex_0a.hex_aa.Thm_Formalism_L2_SG_Pf_CapCoef_conj_star
-- name    : Formalism.L2.SG.Pf.CapCoef.conj_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:48:30.923375+00:00
-- url     : https://prove2.me/theorems/0aaab98b-34df-5bf3-8748-eedf37816c17
-- title:
--   Cap Coef: conj star
-- statement:
--   The Cap Coef construction uses the conj star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CapCoefGen.lean#L31-L36

import Mathlib
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Definitions.hex_e9.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QuasiDeterminantConjInv
import Definitions.hex_6a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_AdjointEquivalence
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_30.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CapCoefGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CapCoef
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {P Q : Matrix (Fin n) (Fin n) ℂ}

theorem Formalism.L2.SG.Pf.CapCoef.conj_star (hQP : Q * P = 1) (hPQ : P * Q = 1) (Z : Matrix (Fin n) (Fin n) ℂ) :
    P * ((Pᴴ * Jm ε * P)⁻¹ * Zᴴ * (Pᴴ * Jm ε * P)) * Q = Jm ε * (P * Z * Q)ᴴ * Jm ε := by sorry
