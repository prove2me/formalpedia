-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.Kcol_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:42:48.125749+00:00
-- url     : https://prove2.me/submissions/166f11c5-e275-4fa3-8d25-50800619f2c9

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_43.hex_7e.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_colStep_congr
import Theorems.hex_b9.hex_6c.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_Kcol_ge
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_4d.hex_e9.Thm_Formalism_MainNotions_G_Joints_Kcol_succ
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution (R : Type*) [CommRing R] {N n : ℕ} (mu mu' : Fin (N + 1) → Fin n → ℤ) (c c' : ℤ)
    (hc : 1 ≤ c ↔ 1 ≤ c') (hh : ∀ i, colH (mu i) c = colH (mu' i) c') :
    ∀ j, Kcol R mu c j = Kcol R mu' c' j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j < N
    · rw [Kcol_succ R mu c j h, Kcol_succ R mu' c' j h, ih, hh, hh, colStep_congr hc]
    · rw [Kcol_ge R mu c j h, Kcol_ge R mu' c' j h, ih]
end Formalism.MainNotions.G.Joints.PlaneGramSpan
