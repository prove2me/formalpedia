-- Prove2me | solution 1 for CrystallineSemistableComparison.D.fin_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:59:12.547864+00:00
-- url     : https://prove2.me/submissions/a45e6bc0-85d7-49bb-abdc-0176a5a17c87

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_4e.hex_72.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_CechTens
import Theorems.hex_35.hex_3d.Thm_CrystallineSemistableComparison_D_Leaf_cov_comp
import Theorems.hex_b2.hex_cd.Thm_CrystallineSemistableComparison_D_Leaf_cov_mono
import Theorems.hex_1a.hex_5d.Thm_GlobalTheory_CompanionTheory_CovComp_cov_comp
import Theorems.hex_a8.hex_1d.Thm_GlobalTheory_CompanionTheory_CovMono_cov_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (r : ℕ → A) (𝓔 : Set (Set (MvPolynomial (Fin 3) A))), Pf p A → IsRt p r → (∀ E ∈ 𝓔, ∀ (B : Type) [CommRing B] [Algebra A B], Pf p B → ∃ (B₁ : Type) (_ : CommRing B₁) (_ : Algebra B B₁), Pf p B₁ ∧ Cov p (fun k => algebraMap A B (r k)) B₁ ∧ Pt ((algebraMap B B₁).comp (algebraMap A B)) E) → ∀ J : Set (Set (MvPolynomial (Fin 3) A)), J.Finite → J ⊆ 𝓔 → ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Pf p B ∧ Cov p r B ∧ ∀ E ∈ J, Pt (algebraMap A B) E := by
  intro p _ A _ r 𝓔 hA hr h J hJ
  induction J, hJ using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨A, inferInstance, inferInstance, hA, (Leaf.cov_mono p A r).1, fun _ h => h.elim⟩
  | @insert E J _ _ ih =>
    intro hs
    obtain ⟨B, _, _, hB, hc, hp⟩ := ih fun x hx => hs (Or.inr hx)
    obtain ⟨B₁, _, _, hB₁, hc₁, hp₁⟩ := h E (hs (Or.inl rfl)) B hB
    let _ : Algebra A B₁ := ((algebraMap B B₁).comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine ⟨B₁, inferInstance, inferInstance, hB₁, Leaf.cov_comp p A B B₁ r hA hB hr hc hc₁, ?_⟩
    rintro E' (rfl | h')
    · exact hp₁
    · obtain ⟨y, hy⟩ := hp E' h'
      refine ⟨algebraMap B B₁ ∘ y, fun q hq => ?_⟩
      have := congrArg (algebraMap B B₁) (hy q hq)
      rwa [MvPolynomial.eval₂_comp_left, map_zero] at this
end CrystallineSemistableComparison.D
