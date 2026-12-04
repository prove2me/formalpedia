-- Prove2me | Theorems.hex_0c.hex_99.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_ae_weight
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyCV.ae_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:13.528985+00:00
-- url     : https://prove2.me/theorems/0c992eb3-2ba8-5215-b5f6-772c06139dcc
-- title:
--   Energy CV: ae weight
-- statement:
--   The Energy CV construction uses the ae weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L128-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L128-L178

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.EnergyCV.ae_weight (k : ℕ) (hk : 1 ≤ k) (T T' : ℝ) (lam : Fin r → ℝ) (hlam : ∀ a, 0 < lam a)
    (F : (Fin r → ℂ) × ℂ → ℝ) :
    ∀ᵐ c ∂(dcC (r := r)), (GoodC T T').indicator
        (fun c => ENNReal.ofReal (Gv T T' (Matrix.diagonal c) ^ (k - 1) * JacV (Matrix.diagonal c) * F (phiC lam c))) c =
      ENNReal.ofReal (kapC k lam * (Formalism.QuantumDeterminants.bcWeight k r T T' (phiC lam c) * F (phiC lam c))) := by sorry
