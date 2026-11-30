-- Prove2me | solution 1 for GlobalTheory.CuspFactor.regular_of_distinct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:09.294616+00:00
-- url     : https://prove2.me/submissions/de98ff6b-7ae6-445e-82d4-a43268b16480

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_CuspFactor_nontrivial_of_irr
import Theorems.hex_3e.hex_6c.Thm_GlobalTheory_CuspFactor_exists_factor
import Theorems.hex_32.hex_66.Thm_GlobalTheory_CuspFactor_isoGL_iff_sameFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CuspFactor
theorem _root_.solution [Finite F] {b : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
    (hσ : IsCuspDatum b σ) (hd : BlockEmbeddingFactors.DistinctFactors b σ) :
    ∃ (d : ℕ → ℕ) (W : ℕ → Type) (_ : ∀ c, AddCommGroup (W c)) (_ : ∀ c, Module ℂ (W c))
      (ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)), BlockProductIsomorphism.IsRegularCusp b σ d W ρ := by
  have := nontrivial_of_irr σ hσ.irr
  choose W i1 i2 ρ hρ using exists_factor hσ
  exact ⟨_, W, i1, i2, ρ, hσ, fun c _ => hρ c, fun c hc c' hc' hne hs =>
    hd c hc c' hc' hne ((isoGL_iff_sameFactor (hρ c) (hρ c')).1 hs)⟩
end GlobalTheory.CuspFactor
