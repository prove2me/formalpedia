-- Prove2me | Theorems.hex_1d.hex_cf.Thm_Formalism_L2_SG_Pf_BesselExpansion_theoremB_expansion_bound
-- name    : Formalism.L2.SG.Pf.BesselExpansion.theoremB_expansion_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:04.346102+00:00
-- url     : https://prove2.me/theorems/1dcf594d-48ab-503c-8dd0-718a3c83441a
-- title:
--   Bessel Expansion: theorem B expansion bound
-- statement:
--   The Bessel Expansion construction uses the theorem B expansion bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TBBTie.lean#L94-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TBBTie.lean#L94-L158

import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Definitions.hex_05.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TopLevelBesselOfHypothesis
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.BigCellDensity
open scoped InnerProductSpace

theorem Formalism.L2.SG.Pf.BesselExpansion.theoremB_expansion_bound {r A e n' : ℕ} {b C₄ G Pc nn VV Ew : ℝ} {jN jR : ENNReal}
    (hb2 : 2 ≤ b) (he : 4 ≤ e) (hC4 : 0 ≤ C₄) (hG : 0 < G) (hn : 0 ≤ nn) (hPc0 : 0 ≤ Pc)
    (hPc : Pc ≤ Real.pi ^ (2 * (2 * r + 2) ^ 2)) (hA' : n' ≤ A) (hEw : Ew = nn * VV)
    (hB : ENNReal.ofReal Ew ≤ ENNReal.ofReal (b ^ (C₄ * ((2 * r + 2 : ℕ) : ℝ) ^ 4) * G⁻¹ ^ n') * jN)
    (hJ : jN ≤ ENNReal.ofReal (Real.pi ^ (2 * (2 * r + 2) ^ 2)) * jR) :
    ENNReal.ofReal nn * ENNReal.ofReal (Pc * VV) ≤
      ENNReal.ofReal (b ^ ((C₄ + 8) * ((2 * r + 2 : ℕ) : ℝ) ^ e) * max 1 (1 / G) ^ A) * jR := by sorry
