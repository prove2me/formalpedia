-- Prove2me | solution 1 for GlobalTheory.HomCovolume.vInv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:30:12.98824+00:00
-- url     : https://prove2.me/submissions/a65ea16d-559a-43f0-a2cb-f05e6ea21321

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HomCovolume
theorem _root_.solution (hE : IsTotallyComplex E) :
    Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces E * √|(discr E : ℝ)| := by
  have hf : Formalism.HermitianLatticesTheory.fDeg E = InfinitePlace.nrComplexPlaces E := by
    rw [Formalism.HermitianLatticesTheory.fDeg, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  have hpos : 0 < Formalism.HermitianLatticesTheory.fDeg E := Fintype.card_pos

  rw [Formalism.HermitianLatticesTheory.vInv, div_pow, ← Real.rpow_natCast (|(discr E : ℝ)| ^ _), ← Real.rpow_mul (abs_nonneg _),
    Real.sqrt_eq_rpow, hf, div_eq_mul_inv, mul_comm, inv_pow]
  congr 2
  rw [← hf]
  field_simp
end GlobalTheory.HomCovolume
