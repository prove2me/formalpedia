-- Prove2me | solution 1 for GlobalTheory.NModHigh.X_pow_smul_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:54:38.709903+00:00
-- url     : https://prove2.me/submissions/2eafef99-3093-43fb-902e-c2d487910ac9

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a]
namespace GlobalTheory.NModHigh
theorem _root_.solution (P : PhiMod O K l e a ι) (i : ℕ) {v : Vec K a ι} (hv : v ∈ MMHigh P) :
    (X : K⟦X⟧) ^ i • v ∈ MMHigh P := by
  change v ∈ SHigh O K l e • P.MM at hv
  change _ ∈ SHigh O K l e • P.MM
  have h1 := (SHigh O K l e • P.MM).smul_mem (⟨X ^ i, pow_mem HasU.X_mem i⟩ : S O K e) hv
  rw [Subalgebra.smul_def] at h1
  exact h1
end GlobalTheory.NModHigh
