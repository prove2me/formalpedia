-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Tf.Loc.normGL_mem_unitGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:59.672639+00:00
-- url     : https://prove2.me/submissions/e9efec58-a1bc-4ed2-9927-119a9f16a0f0

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_54.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSecondProperty
import Theorems.hex_10.hex_e7.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Tf GlobalTheory.CompanionTheory.Tf.Loc
namespace GlobalTheory.CompanionTheory.Tf.Loc
theorem _root_.solution {k E : Type} [Field k] [Field E] [ValuativeRel E] [Algebra k E] {n : ℕ}
    (σ : E ≃ₐ[k] E)
    (hστ : ∀ (τ : E ≃ₐ[k] E) (g : GL (Fin n) E),
      sigmaGL τ g ∈ unitGL (n := Fin n) E ↔ g ∈ unitGL (n := Fin n) E)
    {u : GL (Fin n) E} (hu : u ∈ unitGL (n := Fin n) E) :
    normGL σ u ∈ unitGL (n := Fin n) E := by
  refine Subgroup.list_prod_mem _ ?_
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  rw [← sigmaGL_pow]
  exact (hστ _ _).2 hu
end GlobalTheory.CompanionTheory.Tf.Loc
