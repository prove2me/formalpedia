-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogConv.near_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:20.579137+00:00
-- url     : https://prove2.me/submissions/d864316a-7f8e-4f92-b544-4f8567173a01

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}
namespace GlobalTheory.CompanionTheory.LTPer.LogConv
theorem _root_.solution (E : PerEnv S F ϖ) (k : ℕ) {x : B} (h : ∀ m, Near S ϖ (F k) m x) : x ∈ F k := by
  obtain ⟨s, hs, h0⟩ := h 0
  have hs' : s ∈ F k := E.closed k s hs (fun m => by
    obtain ⟨s', hs', h'⟩ := h m
    refine ⟨s', hs', ?_⟩
    have := (F k).sub_mem h' h0
    convert this using 1; ring)
  have := (F k).add_mem h0 hs'
  convert this using 1; ring
end GlobalTheory.CompanionTheory.LTPer.LogConv
