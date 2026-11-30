-- Prove2me | solution 1 for GlobalTheory.Published.SiegelModel.std_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:27.806129+00:00
-- url     : https://prove2.me/submissions/43ed7d9d-db26-4271-ac53-ac4dd87e3509

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Theorems.hex_52.hex_ea.Thm_GlobalTheory_Published_SiegelModel_conjInv_std
import Theorems.hex_39.hex_4e.Thm_GlobalTheory_Published_SiegelModel_full_std
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_c3.hex_9b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_deg_stdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
namespace GlobalTheory.Published.SiegelModel
theorem _root_.solution (H : AbsoluteSiegel) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (h' : HermFam K' (Fin m → K')) (x : Fin m → K'),
      IsBC (stdHerm K m) h' ∧ x ≠ 0 ∧ - Real.log m / 2 - ε ≤ deg h' (lineLat (latBC K' (stdLat K m)) x) := by
  obtain ⟨K', i1, i2, i3, h', x, a, b, c⟩ := H K m (stdHerm K m) (stdLat K m) hm conjInv_std full_std ε hε
  refine ⟨K', i1, i2, i3, h', x, a, b, ?_⟩
  rw [deg_stdLat] at c
  simpa [neg_div] using c
end GlobalTheory.Published.SiegelModel
