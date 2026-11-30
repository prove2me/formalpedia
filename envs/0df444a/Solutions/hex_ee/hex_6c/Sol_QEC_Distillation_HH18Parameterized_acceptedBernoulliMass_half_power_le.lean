-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.acceptedBernoulliMass_half_power_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T18:02:33.126745+00:00
-- url     : https://prove2.me/submissions/cc5870e2-743e-4427-a019-08df072bc785

import Definitions.hex_bc.hex_98.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PhysicalEndpoint
import Definitions.hex_bc.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SuccessResidual
import Theorems.hex_42.hex_35.Thm_QEC_Distillation_HH18Parameterized_acceptedBernoulliMass_allZeroWord_le

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Parameterized.instSuccessClassicalDecidable
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution {w r m : Nat}
    (h : Admissible w r m) (epsilon : HH18NoisyInput.DiagonalErrorRate) :
    (1 / 2 : ℝ) ^ physicalInputCount m w ≤ acceptedBernoulliMass w r m epsilon := by
  calc
    (1 / 2 : ℝ) ^ physicalInputCount m w ≤
        (1 - epsilon.1) ^ physicalInputCount m w := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith [epsilon.property.2]
    _ ≤ acceptedBernoulliMass w r m epsilon :=
      acceptedBernoulliMass_allZeroWord_le h epsilon
end QEC.Distillation.HH18Parameterized
