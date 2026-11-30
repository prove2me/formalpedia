-- Prove2me | solution 1 for GlobalTheory.Amp.YInv.mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:56:48.390412+00:00
-- url     : https://prove2.me/submissions/cc13723e-0b91-4308-b185-817281f3b56c

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.YInv
private theorem isUnit_det_of_mem_UWset (k r : ℕ) : IsUnit (Hpk k r).det := by
  have h := congrArg Matrix.det (hpkFacts k r).2.1
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact ⟨⟨_, _, h, h⟩, rfl⟩
variable {k r : ℕ}
end GlobalTheory.Amp.YInv
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}
namespace GlobalTheory.Amp.YInv
theorem _root_.solution {g h : Mat k r} (hg : g ∈ GG k r) (hh : h ∈ GG k r) : g * h ∈ GG k r :=
  (uHGroup _ (Hpk k r) (isUnit_det_of_mem_UWset k r)).2.1 g hg h hh
end GlobalTheory.Amp.YInv
