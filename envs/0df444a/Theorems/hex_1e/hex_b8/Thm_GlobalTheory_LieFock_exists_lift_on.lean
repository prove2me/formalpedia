-- Prove2me | Theorems.hex_1e.hex_b8.Thm_GlobalTheory_LieFock_exists_lift_on
-- name    : GlobalTheory.LieFock.exists_lift_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:03:10.045625+00:00
-- url     : https://prove2.me/theorems/1eb8c6f4-9632-53f8-bb21-d101390c3e86
-- title:
--   Lie Fock: exists lift on
-- statement:
--   The Lie Fock construction uses the exists lift on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealLieAlgebraActsByFockOperatorsUpToScalars.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealLieAlgebraActsByFockOperatorsUpToScalars.lean#L14-L43

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_e1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealLieAlgebraActsByFockOperatorsUpToScalars
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Formalism.IndefR.Datum

theorem GlobalTheory.LieFock.exists_lift_on {ι X : Type} [DecidableEq ι] (M : Submodule ℂ (X → ℂ)) (A : ι → (X → ℂ) → (X → ℂ))
    (a b : ι → Module.End ℂ M) (hA : ∀ i (g : M), A i g = a i g) (haa : ∀ i j, a i * a j = a j * a i)
    (hba : ∀ i j, b i * a j = a j * b i + (if i = j then (1 : ℂ) else 0) • 1) (f : M) (S : Set ι)
    (hf : ∀ i ∈ S, b i f = 0) :
    ∃ E : MvPolynomial ι ℂ →ₗ[ℂ] M, (∀ Q, pureTensorL A (f : X → ℂ) Q = E Q) ∧
      (∀ v Q, E (MvPolynomial.X v * Q) = a v (E Q)) ∧ ∀ v ∈ S, ∀ Q, E (MvPolynomial.pderiv v Q) = b v (E Q) := by sorry
