-- Prove2me | solution 1 for GlobalTheory.EtC.GmStep.FinSH.induction_principle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:31:30.368175+00:00
-- url     : https://prove2.me/submissions/2d730ce8-06d4-4bb0-8f30-04a8d85c1f10

import Mathlib
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInduction
import Theorems.hex_51.hex_da.Thm_GlobalTheory_EtC_GmStep_FinSH_sh_of_finite_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.FinSH
open IsLocalRing
namespace GlobalTheory.EtC.GmStep.FinSH
theorem _root_.solution : ∀ (A : Type) [CommRing A], SH A → ∀ (P : ∀ (T : Type) [CommRing T] [Algebra A T], Prop),
  (∀ (T T' : Type) [CommRing T] [CommRing T'] [Algebra A T] [Algebra A T'], (T ≃ₐ[A] T') → P T → P T') →
  (∀ (T : Type) [CommRing T] [Algebra A T], Subsingleton T → P T) →
  (∀ (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂] [Algebra A T₁] [Algebra A T₂], Module.Finite A T₁ → Module.Finite A T₂ →
    P T₁ → P T₂ → P (T₁ × T₂)) →
  (∀ (T : Type) [CommRing T] [Algebra A T], Module.Finite A T → SH T → P T) →
  ∀ (T : Type) [CommRing T] [Algebra A T], Module.Finite A T → P T := by
  intro A _ hA P hiso hsub hprod hsh T _ _ hT
  obtain ⟨hH, hk⟩ := hA
  obtain ⟨ι, hι, S, _, _, e, hS⟩ := _root_.P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99 A T
  have key : ∀ (α : Type) [Finite α] (S : α → Type) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)],
      (∀ i, Module.Finite A (S i) ∧ SH (S i)) → P (∀ i, S i) := by
    intro α _
    induction α using Finite.induction_empty_option with
    | of_equiv e' ih =>
      intro S _ _ hS'
      exact hiso _ _ (AlgEquiv.piCongrLeft A S e') (ih (fun a => S (e' a)) (fun a => hS' (e' a)))
    | h_empty =>
      intro S _ _ _
      exact hsub _ inferInstance
    | h_option ih =>
      intro S _ _ hS'
      refine hiso _ _ (optionProdEquiv A S).symm ?_
      haveI : ∀ a, Module.Finite A (S (some a)) := fun a => (hS' (some a)).1
      exact hprod _ _ (hS' none).1 inferInstance (hsh _ (hS' none).1 (hS' none).2)
        (ih (fun a => S (some a)) (fun a => hS' (some a)))
  refine hiso _ _ e.symm (key ι S fun i => ⟨(hS i).2, ?_⟩)
  haveI := (hS i).1
  haveI := (hS i).2
  exact sh_of_finite_local A (S i) ⟨hH, hk⟩
end GlobalTheory.EtC.GmStep.FinSH
