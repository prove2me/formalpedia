-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep_of_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:02.32031+00:00
-- url     : https://prove2.me/submissions/c6956dfd-eace-4cb7-b6c6-25807cc818e9

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_da.hex_c3.Thm_GroundTheory_Automorphic_subquotientMk_surjective
import Theorems.hex_33.hex_53.Thm_GroundTheory_Automorphic_subrepInclusionOfLE_injective
import Theorems.hex_56.hex_d1.Thm_GroundTheory_Automorphic_exact_subrepInclusionOfLE_subquotientMk
import Theorems.hex_1c.hex_0a.Thm_GroundTheory_Automorphic_isIrreducible_subquotientRep
import Theorems.hex_fb.hex_99.Thm_GroundTheory_Automorphic_HasFiniteLength_exists_compositionSeries
import Theorems.hex_76.hex_b7.Thm_GroundTheory_Automorphic_hasFiniteLength_of_exact
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_9f.hex_41.Thm_GroundTheory_Automorphic_Parabolic_exact_jacquetMap
import Theorems.hex_dd.hex_93.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_quotient
import Theorems.hex_71.hex_b5.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_injective
import Theorems.hex_a0.hex_ae.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_surjective
import Theorems.hex_bf.hex_e7.Thm_GroundTheory_Automorphic_hasFiniteLength_of_subsingleton
import Theorems.hex_59.hex_85.Thm_GroundTheory_Automorphic_hasFiniteLength_of_surjective
import Theorems.hex_6a.hex_2b.Thm_GroundTheory_Automorphic_isSmooth_subrep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hπ : IsSmooth π) (hfl : HasFiniteLength π)
    (β : Fin n → ℕ)
    (H : ∀ (V' : Type u) [AddCommGroup V'] [Module ℂ V'] (π' : Representation ℂ (GL (Fin n) F) V')
      [π'.IsIrreducible], IsSmooth π' → IsSubquotient π' π → HasFiniteLength (jacquetRep F n β π')) :
    HasFiniteLength (jacquetRep F n β π) := by
  obtain ⟨k, S, h0, hk, hcov⟩ := hfl.exists_compositionSeries
  have key : ∀ j ≤ k, HasFiniteLength (jacquetRep F n β (S j).toRepresentation) := by
    intro j hj
    induction j with
    | zero =>
      have hS0 : ∀ v, v ∈ (S 0).toSubmodule → v = 0 := fun v hv => by
        rw [h0] at hv
        exact (Submodule.mem_bot ℂ).1 hv
      have : Subsingleton (S 0).toSubmodule :=
        ⟨fun a b => Subtype.ext ((hS0 _ a.2).trans (hS0 _ b.2).symm)⟩
      have : Subsingleton (JacquetModule F n β (S 0).toRepresentation) :=
        ⟨fun a b => by
          obtain ⟨a, rfl⟩ := Representation.Coinvariants.mk_surjective _ a
          obtain ⟨b, rfl⟩ := Representation.Coinvariants.mk_surjective _ b
          rw [Subsingleton.elim a b]⟩
      exact hasFiniteLength_of_subsingleton
    | succ j ih =>
      have hcj := hcov j (by omega)
      have := isIrreducible_subquotientRep hcj
      have hs : ∀ i, IsSmooth (S i).toRepresentation := fun i => isSmooth_subrep hπ _
      have hq : IsSmooth (subquotientRep (S j) (S (j + 1))) :=
        isSmooth_quotient (hs _) _ _
      exact hasFiniteLength_of_exact (jacquetMap F n β (subrepInclusionOfLE hcj.le))
        (jacquetMap F n β (subquotientMk (S j) (S (j + 1))))
        (jacquetMap_injective (hs _) (hs _) _ (subrepInclusionOfLE_injective hcj.le) β)
        (exact_jacquetMap (hs _) hq _ _ (exact_subrepInclusionOfLE_subquotientMk hcj.le))
        (ih (by omega))
        (H _ (subquotientRep (S j) (S (j + 1))) hq
          ⟨S (j + 1), subquotientMk _ _, subquotientMk_surjective _ _⟩)
  refine hasFiniteLength_of_surjective (jacquetMap F n β (subrepInclusion (S k)))
    (jacquetMap_surjective _ (fun v => ⟨⟨v, ?_⟩, rfl⟩) β) (key k le_rfl)
  rw [hk]
  trivial
end GroundTheory.Automorphic.Parabolic
