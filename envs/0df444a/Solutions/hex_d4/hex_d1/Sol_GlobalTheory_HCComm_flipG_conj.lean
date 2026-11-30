-- Prove2me | solution 1 for GlobalTheory.HCComm.flipG_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:07:39.209856+00:00
-- url     : https://prove2.me/submissions/583c5f75-f6ed-44f2-8a62-134ac494815a

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_a1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlipSimilar
import Theorems.hex_a1.hex_33.Thm_GlobalTheory_HCComm_flip_similar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCComm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.HCComm
theorem _root_.solution {n : ℕ} (x : Gn g n) : ∃ p : Gn g n, flipG x = p * x * p⁻¹ := by
  obtain ⟨P, hP, hPx⟩ := flip_similar (x : Mt g n)
  refine ⟨hP.unit, Units.ext ?_⟩
  have h1 : ((hP.unit : Gn g n) : Mt g n) = P := hP.unit_spec
  have h2 : ((hP.unit : Gn g n) : Mt g n) * ((hP.unit⁻¹ : Gn g n) : Mt g n) = 1 := hP.unit.mul_inv
  rw [h1] at h2
  rw [flipG_coe, Units.val_mul, Units.val_mul, h1, hPx, Matrix.mul_assoc, h2, Matrix.mul_one]
end GlobalTheory.HCComm
