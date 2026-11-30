-- Prove2me | solution 1 for GlobalTheory.NModHigh.coord_dvd_of_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:48.678058+00:00
-- url     : https://prove2.me/submissions/ecf2093c-6305-46f3-a29b-e95e0e7c7674

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree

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
theorem _root_.solution (P : PhiMod O K l e a ι) {v : Vec K a ι} (hv : v ∈ MMHigh P)
    (τ : ZMod a) (i : ι) : (X : K⟦X⟧) ^ (l * e) ∣ (P.mxInv τ *ᵥ v τ) i := by
  change v ∈ SHigh O K l e • P.MM at hv
  refine Submodule.smul_induction_on
    (p := fun v => ∀ τ i, (X : K⟦X⟧) ^ (l * e) ∣ (P.mxInv τ *ᵥ v τ) i) hv ?_ ?_ τ i
  · intro s hs m _ τ i
    have h1 : (s • m) τ = (s : K⟦X⟧) • m τ := rfl
    rw [h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (mem_SHigh.1 hs) _
  · intro x y hx hy τ i
    rw [Pi.add_apply, Matrix.mulVec_add, Pi.add_apply]
    exact dvd_add (hx τ i) (hy τ i)
end GlobalTheory.NModHigh
