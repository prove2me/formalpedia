-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.diff_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:23:59.413808+00:00
-- url     : https://prove2.me/submissions/81bffc83-ab11-419e-9a96-b53f8ac30aa1

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_68.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_isOpen_Uw
import Theorems.hex_48.hex_a7.Thm_Formalism_MainNotions_BridgeLemma_psi_Uw
import Theorems.hex_6b.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_Uw_eq
import Theorems.hex_96.hex_96.Thm_Formalism_MainNotions_BridgeLemma_approx_gen
import Theorems.hex_d2.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_psi_of_approx
import Theorems.hex_cb.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_bad_finite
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (x : E) (hx : ∀ z : 𝓞 E, ∃ n : ℤ, Algebra.trace ℚ E (x * (z : E)) = n) (p : HeightOneSpectrum (𝓞 F)) :
    (A p).ιE x * algebraMap _ _ (δ p) ∈ (A p).O := by
  refine (H.dual p _).1 fun y hy => ?_
  obtain ⟨z, hz, hz'⟩ := approx_gen H p (fun p' => Uw A δ p' ((A p').ιE x)) (fun p' => isOpen_Uw H _ _)
    (fun p' u hu => hu.1)
    ((bad_finite H x).subset (by
      intro p' hp' hmem
      exact hp' (Uw_eq p' _ hmem))) y hy
  refine psi_of_approx H p x y z hz ?_
  obtain ⟨n, hn⟩ := hx z
  have h1 := (H.pf (x * (z : E))).2
  rw [finprod_eq_single _ p (by
    intro p' hne
    rw [map_mul]
    exact psi_Uw H p' _ _ (hz' p' hne)), hn] at h1
  rw [h1]
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩
end Formalism.MainNotions.BridgeLemma
