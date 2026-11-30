-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.gridCh_len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:39:44.363385+00:00
-- url     : https://prove2.me/submissions/ee08e5e6-94ac-4bff-8446-d9a2fee5f776

import Mathlib
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_cb.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierGrids

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Sz
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (c : Cfg) (l N : ℕ) (hN : 3 ≤ N) (hlen : 6 * (N : ℝ) ^ 3 + 6 * N ≤ c.Del / 2 - 5 / 2) :
    ((c.Del / 2 - c.v l) - (5 / 2 - c.v l)) / (7 * N) ≤ ((c.Del / 2 - c.v l) - (5 / 2 - c.v l)) / (6 * N) - 1 := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hI : (c.Del / 2 - c.v l) - (5 / 2 - c.v l) = c.Del / 2 - 5 / 2 := by ring
  rw [hI]
  have h9 : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h42 : 42 * (N : ℝ) ≤ c.Del / 2 - 5 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ))]
  rw [div_le_iff₀ (by positivity)]
  have : (c.Del / 2 - 5 / 2) / (6 * N) * (7 * N) = (7 / 6) * (c.Del / 2 - 5 / 2) := by field_simp
  rw [sub_mul, this]
  nlinarith
end Formalism.L2.SG.Pf.CarrierSz
