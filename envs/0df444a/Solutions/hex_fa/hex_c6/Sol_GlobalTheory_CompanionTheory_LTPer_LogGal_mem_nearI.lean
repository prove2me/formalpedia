-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.mem_nearI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:01.748125+00:00
-- url     : https://prove2.me/submissions/6950720c-b34d-405c-8e61-620e030bf24d

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
namespace GlobalTheory.CompanionTheory.LTPer.LogGal
theorem _root_.solution (hϖ : ϖ ∈ S) {k m : ℕ} {x : S} :
    x ∈ nearI S F hϖ k m ↔ Near S ϖ (F k) m (x : B) := by
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine ⟨c, c.2, ?_⟩
    have hb' : ((b : S) : B) ∈ F k := hb
    have e : ((c * (⟨ϖ, hϖ⟩ : S) ^ m + b : S) : B) - ϖ ^ m * (c : B) = (b : B) := by
      push_cast
      ring
    rw [e]
    exact hb'
  · rintro ⟨s, hs, hx⟩
    refine Submodule.mem_sup.2 ⟨(⟨s, hs⟩ : S) * (⟨ϖ, hϖ⟩ : S) ^ m,
      Ideal.mem_span_singleton'.2 ⟨_, rfl⟩, x - (⟨s, hs⟩ : S) * (⟨ϖ, hϖ⟩ : S) ^ m, ?_, by ring⟩
    have e : ((x - (⟨s, hs⟩ : S) * (⟨ϖ, hϖ⟩ : S) ^ m : S) : B) = (x : B) - ϖ ^ m * s := by
      push_cast
      ring
    show ((x - (⟨s, hs⟩ : S) * (⟨ϖ, hϖ⟩ : S) ^ m : S) : B) ∈ F k
    rw [e]
    exact hx
end GlobalTheory.CompanionTheory.LTPer.LogGal
