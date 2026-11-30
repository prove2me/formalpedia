-- Prove2me | solution 1 for Formalism.IndefR.flipTwoThree.side_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:12:32.968658+00:00
-- url     : https://prove2.me/submissions/b2d646fe-4b98-435c-b2ae-e8b1e73a49d5

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}
namespace Formalism.IndefR.flipTwoThree
theorem _root_.solution (hD : DeterminantInUnitaryOne) (hR : RatDetP) (hSp : SplitDetP) (V : HSp D) (hCV : CharDet V)
    (hU1 : SecondCharacterFact D) (f : GA D V → ℂ) (hf1 : ∀ g, ‖f g‖ = 1) (h1 : f 1 = 1)
    (hmul : ∀ g g', f (g * g') = f g * f g') (hcont : Continuous f) (hrat : ∀ γ ∈ GQ V, f γ = 1)
    (hsplit : ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → (∃ x, IsDetAt e V g x) → f g = 1) (g : GA D V) :
    f g = 1 := by
  obtain ⟨lam, hlamc, hlam⟩ := hCV (toCircle f hf1 h1 hmul) (Continuous.subtype_mk hcont _)
  have key : ∀ (g : GA D V) (x : FirstPropositionFrame D), (((x : (AE D)ˣ)) : AE D) = (mt V g).det →
      f g = ((lam x : Circle) : ℂ) := by
    intro g x hx
    rw [← hlam g x hx]; rfl
  rcases Nat.eq_zero_or_pos V.rank with hn | hn
  · have hdet : (mt V g).det = 1 := by
      have : IsEmpty (Fin V.rank) := by rw [hn]; infer_instance
      exact Matrix.det_isEmpty
    rw [key g 1 (by rw [hdet]; rfl), map_one, Circle.coe_one]
  · have hlam1 : ∀ x, lam x = 1 := by
      refine hU1 lam hlamc ?_ ?_
      · intro x q hxq
        have hq : incA D q * cA D (incA D q) = 1 := by rw [← hxq]; exact x.2
        obtain ⟨γ, hγ, hdet⟩ := hR D V hn q hq
        have h2 := key γ x (by rw [hdet, hxq])
        rw [hrat γ hγ] at h2
        exact Circle.ext (by rw [Circle.coe_one]; exact h2.symm)
      · intro e he x hx
        obtain ⟨g, hgS, hgD, hdet⟩ := hSp D V hn e he (x : (AE D)ˣ) x.2 hx
        have h2 := key g x hdet.symm
        rw [hsplit e he g hgS hgD] at h2
        exact Circle.ext (by rw [Circle.coe_one]; exact h2.symm)
    rw [key g (detU hD V g) rfl, hlam1, Circle.coe_one]
end Formalism.IndefR.flipTwoThree
