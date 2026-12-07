-- Prove2me | Theorems.hex_35.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_basis_of_duality_2429d515221e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_basis_of_duality_2429d515221e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:30:42.745396+00:00
-- url     : https://prove2.me/theorems/35a62906-fe7a-54e9-949e-4c946e1fd6f6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists basis of duality 2429d515221e: P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists basis of duality 2429d515221e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists basis of duality 2429d515221e construction uses the P2 M Global Theory Companion Theory Hypotheses  Adapted Basis exists basis of duality 2429d515221e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/OrthogonalSubspaceWittFrameExtension.lean#L14-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/OrthogonalSubspaceWittFrameExtension.lean#L14-L131

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameConjugateGramInv
import Definitions.hex_c2.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtension
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.AdaptedBasis

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_basis_of_duality_2429d515221e {E : Type} [Field E] {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) E)
    (A B : Matrix (Fin m) (Fin n) E) (hAX : A * X = 1) (hAY : A * Y = 0) (hBX : B * X = 0) (hBY : B * Y = 1) :
    2 * m ≤ n ∧ ∃ C : GL (Fin n) E,
      (∀ (i : Fin n) (j : Fin m), i.val = j.val → ∀ k, C.1 k i = X k j) ∧
      (∀ (i : Fin n) (j : Fin m), i.val + j.val + 1 = n → ∀ k, C.1 k i = Y k j) ∧
      (∀ i : Fin n, m ≤ i.val → i.val + m < n →
        A *ᵥ (fun k => C.1 k i) = 0 ∧ B *ᵥ (fun k => C.1 k i) = 0) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«AdaptedBasis».«exists_basis_of_duality» := P2M_GlobalTheory_CompanionTheory_Hypotheses__AdaptedBasis_exists_basis_of_duality_2429d515221e
