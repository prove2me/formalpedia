-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.hypotheses_of_local_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:43:47.70732+00:00
-- url     : https://prove2.me/submissions/5bc4714a-048e-4150-9355-691531a9b30e

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {D : D7}
namespace Formalism.MainNotions.LargeLevelLemmas
theorem _root_.solution {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
    {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i}
    {dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i} {lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ}
    {e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ} {cB : ℕ} (h : admitted i r ρ π)
    (hR : Formalism.MainNotions.TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow) (hL : Formalism.MainNotions.TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc e')
    (hT : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admTB i r π cB) : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admitted i r ρ π dc lenRow e' cB := by
  obtain ⟨-, -, -, -, g1, g2, g3, g4, -, g5, g5x, g6, bk, -, ct, ss, dcm, ep, tie, sh, fo, h2, -, cft⟩ := h
  exact ⟨g1, g2, g3, g4, g5, g5x, g6, bk, hT, hR, hL, ct, ss, dcm, ep, tie, sh, fo, h2, cft⟩
end Formalism.MainNotions.LargeLevelLemmas
