-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.Pf_LvEquiv_grdB_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:34.987147+00:00
-- url     : https://prove2.me/submissions/f43c7c4b-5b05-4f80-a477-9c2ede194eba

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
import Theorems.hex_7b.hex_87.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_grdB_supp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {LL Ks : Type} [Field LL] [CommRing Ks] [Algebra LL Ks]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (x y : HahnSeries ℤ Ks) :
    grdB τ a (x * y) = grdB τ a x * grdB τ a y := by
  ext i
  rw [HahnSeries.coeff_mul (x := grdB τ a x)]
  change algebraMap LL Ks ((a ^ i : LLˣ) : LL) * τ ((x * y).coeff i) = _
  rw [HahnSeries.coeff_mul, map_sum, Finset.mul_sum]
  symm
  refine (Finset.sum_subset (fun ij h => ?_) (fun ij hb hs => ?_)).trans (Finset.sum_congr rfl ?_)
  · rw [Finset.mem_antidiagonal] at h ⊢
    exact ⟨Pf_LvEquiv_grdB_supp τ a x h.1, Pf_LvEquiv_grdB_supp τ a y h.2.1, h.2.2⟩
  · rw [Finset.mem_antidiagonal] at hb hs
    by_cases h1 : ij.1 ∈ (grdB τ a x).support
    · by_cases h2 : ij.2 ∈ (grdB τ a y).support
      · exact absurd ⟨h1, h2, hb.2.2⟩ hs
      · have h0 : (grdB τ a y).coeff ij.2 = 0 := by
          by_contra hc
          exact h2 hc
        rw [h0, mul_zero]
    · have h0 : (grdB τ a x).coeff ij.1 = 0 := by
        by_contra hc
        exact h1 hc
      rw [h0, zero_mul]
  intro ij hij
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  change (algebraMap LL Ks ((a ^ ij.1 : LLˣ) : LL) * τ (x.coeff ij.1)) *
    (algebraMap LL Ks ((a ^ ij.2 : LLˣ) : LL) * τ (y.coeff ij.2)) = _
  rw [map_mul τ, ← hsum, zpow_add, Units.val_mul, map_mul]
  ring
end Formalism.MainNotions.N.Ln03.Pf
