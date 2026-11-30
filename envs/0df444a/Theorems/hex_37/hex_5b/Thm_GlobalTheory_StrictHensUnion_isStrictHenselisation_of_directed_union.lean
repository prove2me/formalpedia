-- Prove2me | Theorems.hex_37.hex_5b.Thm_GlobalTheory_StrictHensUnion_isStrictHenselisation_of_directed_union
-- name    : GlobalTheory.StrictHensUnion.isStrictHenselisation_of_directed_union
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:26.938214+00:00
-- url     : https://prove2.me/theorems/375be646-921d-4ad4-9d4c-5fd1b873aee7
-- title:
--   Strict Hens Union: is Strict Henselisation of directed union
-- statement:
--   The Strict Hens Union construction uses the is Strict Henselisation of directed union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean#L195-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStrictHenselisationOfDirectedUnion.lean#L195-L235

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion

theorem GlobalTheory.StrictHensUnion.isStrictHenselisation_of_directed_union : ∀ (T O : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing O] [Algebra T O]
    [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O] [HenselianLocalRing O]
    [IsSepClosed (IsLocalRing.ResidueField O)],
    (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (Si : ι → Subalgebra (Polynomial T) O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧
      ∀ i, ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Polynomial T) A) (_ : Algebra.Etale (Polynomial T) A)
        (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[(Polynomial T)] Si i)) →
    ∃ (P : Ideal (Polynomial T)) (_ : P.IsPrime) (φ : Localization.AtPrime P →+* O),
      φ.comp (algebraMap (Polynomial T) _) = algebraMap (Polynomial T) O ∧
      GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation φ := by sorry
