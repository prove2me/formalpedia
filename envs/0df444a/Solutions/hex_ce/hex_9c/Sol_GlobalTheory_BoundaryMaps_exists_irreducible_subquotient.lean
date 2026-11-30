-- Prove2me | solution 1 for GlobalTheory.BoundaryMaps.exists_irreducible_subquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:51:46.806482+00:00
-- url     : https://prove2.me/submissions/4872e565-e3e7-4e7a-9248-d4a273807f88

import Mathlib
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundaryVanishingPullback
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Definitions.hex_d5.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IrreducibleTensorCharacter
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_a6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubquotient
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.BoundaryMaps
variable {G H V W U : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.BoundaryMaps
theorem _root_.solution [Nontrivial V] (ρ : Representation ℂ G V) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ G Y),
      τ.IsIrreducible ∧ IsSubquotient τ ρ := by
  let φ := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  haveI : Nontrivial ρ.asModule := inferInstanceAs (Nontrivial V)
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.asModule)
  have hc := CompleteLattice.Iic_coatomic_of_compact_element
    (Submodule.singleton_span_isCompactElement (R := MonoidAlgebra ℂ G) v)
  rcases hc.eq_top_or_exists_le_coatom ⊥ with h | ⟨T, hT, -⟩
  · have h1 : (⊥ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) = Submodule.span _ {v} :=
      congrArg Subtype.val h
    exact absurd (Submodule.span_singleton_eq_bot.1 h1.symm) hv
  · have h1 : T.1 ⋖ Submodule.span _ {v} := (covBy_iff_coatom_Iic T.2).2 hT
    have h2 : φ.symm T.1 ⋖ φ.symm (Submodule.span _ {v}) := (apply_covBy_apply_iff φ.symm).2 h1
    exact ⟨_, _, _, _, isIrreducible_subQuot h2, _,
      ⟨Submodule.mkQ _, fun g => LinearMap.ext fun x => rfl⟩, Submodule.mkQ_surjective _⟩
end GlobalTheory.BoundaryMaps
