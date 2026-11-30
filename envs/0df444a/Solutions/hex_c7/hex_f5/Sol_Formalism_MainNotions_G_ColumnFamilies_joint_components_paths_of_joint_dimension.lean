-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.joint_components_paths_of_joint_dimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:56:44.539303+00:00
-- url     : https://prove2.me/submissions/cfd0f657-63b1-418c-a512-63626ab2100c

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring
import Theorems.hex_5c.hex_2a.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_index_finite
import Theorems.hex_3e.hex_89.Thm_Formalism_MainNotions_LemmaBAlt_positive_path_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h13 : TypeDecompositionsCommute D) (hN2 : LowerSetTypesSpan) (hDim : RestJointDim) : JointComponentsPaths D := by
  intro F _ _ N n LL B lam
  have := standardPath_index_finite N n LL B
  have key := hDim F _ (Fin (N + 1)) (fun _ => Fin n → ℤ) (WI n N LL B) (jointDecompositionData D LL B h13 hN2) lam
  have key' : Module.finrank F ↥(Pol F n B ⊓ (⨅ i : Fin (N + 1), isoSub (glOps F n LL {l | l.val < i.val}) (lam i))) =
      Nat.card {x : WI n N LL B // (fun i => x.1.1.mu i) = lam} := key
  constructor
  · rintro ⟨P, rfl⟩
    rw [key']
    refine Nat.card_congr ⟨fun x => ⟨x.1.1.2, by have := x.1.2; rw [show x.1.1.1.mu = P.mu from x.2] at this; exact this⟩,
      fun I => ⟨⟨(P, I.1), I.2⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨⟨⟨Q, I⟩, hI⟩, hQ⟩
      have : Q = P := Formalism.MainNotions.LemmaBAlt.positive_path_ext hQ
      subst this
      rfl
    · rintro ⟨I, hI⟩
      rfl
  · intro hno
    have h0 : Nat.card {x : WI n N LL B // (fun i => x.1.1.mu i) = lam} = 0 := by
      have : IsEmpty {x : WI n N LL B // (fun i => x.1.1.mu i) = lam} := ⟨fun x => hno ⟨x.1.1.1, x.2⟩⟩
      exact Nat.card_of_isEmpty
    rw [h0] at key'
    have : FiniteDimensional F ↥(Pol F n B) := by
      rw [← (standardPath_basis_any_ring F N n LL B).2]
      have : {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi F P.mu I} =
          Set.range (fun x : WI n N LL B => Psi F x.1.1.mu x.1.2) := by
        ext G
        constructor
        · rintro ⟨P, I, hI, rfl⟩
          exact ⟨⟨(P, I), hI⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x.1.1, x.1.2, x.2, rfl⟩
      rw [this]
      exact FiniteDimensional.span_of_finite F (Set.finite_range _)
    have : FiniteDimensional F
        ↥(Pol F n B ⊓ (⨅ i : Fin (N + 1), isoSub (glOps F n LL {l | l.val < i.val}) (lam i))) :=
      Submodule.finiteDimensional_of_le inf_le_left
    exact Submodule.finrank_eq_zero.1 key'
end Formalism.MainNotions.G.ColumnFamilies
