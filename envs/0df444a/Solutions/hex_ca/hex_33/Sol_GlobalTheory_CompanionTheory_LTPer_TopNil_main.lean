-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.TopNil.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:34:40.575499+00:00
-- url     : https://prove2.me/submissions/19039b83-1019-4abe-839e-e44e5dba3e7a

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_a3.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNearPowerExists
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_CompanionTheory_LTPer_TopNil_near_tch_pow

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.TopNil
namespace GlobalTheory.CompanionTheory.LTPer.TopNil
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (S : Subring (Formalism.Per6.BdRp l)), (∀ a, wB l a ∈ S) →
    ∀ (ϖ : Formalism.Per6.BdRp l), thB l ϖ ≠ 0 → ∀ x : Tl l, ‖thB l (tch l x)‖ < 1 →
      ∃ M : ℕ, 0 < M ∧ Near S ϖ (FB l 1) 1 (tch l x ^ M) :=
  fun S hS ϖ hϖ x hx => near_tch_pow S hS ϖ hϖ x hx
end GlobalTheory.CompanionTheory.LTPer.TopNil
