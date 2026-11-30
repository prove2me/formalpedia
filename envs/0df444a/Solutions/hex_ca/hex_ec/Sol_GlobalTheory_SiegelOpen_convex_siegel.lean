-- Prove2me | solution 1 for GlobalTheory.SiegelOpen.convex_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:52.560866+00:00
-- url     : https://prove2.me/submissions/4fdd2e95-3052-471e-9c6f-bc737d8ec7a5

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Theorems.hex_07.hex_a8.Thm_GlobalTheory_SiegelOpen_isSymm_tauU
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
namespace GlobalTheory.SiegelOpen
theorem _root_.solution (g : ℕ) : Convex ℝ (siegel g) := by
  intro x hx y hy a b ha hb hab
  refine ⟨isSymm_tauU _, ?_⟩
  have e : (tauU (a • x + b • y)).map Complex.im =
      a • (tauU x).map Complex.im + b • (tauU y).map Complex.im := by
    ext i j
    simp [tauU]
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by simpa using hab
    subst this
    simpa using hy.2
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
end GlobalTheory.SiegelOpen
