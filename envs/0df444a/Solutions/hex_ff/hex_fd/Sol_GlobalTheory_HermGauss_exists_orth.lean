-- Prove2me | solution 1 for GlobalTheory.HermGauss.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:58:39.031336+00:00
-- url     : https://prove2.me/submissions/46391419-23b9-4f21-bf10-ad27b8ab3f3e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.HermGauss
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}
namespace GlobalTheory.HermGauss
theorem _root_.solution (hz : ∀ y, β 0 y = 1) (h2 : ∀ x x' y, β (x + x') y = β x y * β x' y)
    (h3 : ∀ (a : R) x y, β (a • x) y = β x (σ a • y)) (X : Submodule R M) :
    ∃ Y : Submodule R M, ∀ y, y ∈ Y ↔ ∀ x ∈ X, β y x = 1 :=
  ⟨{ carrier := {y | ∀ x ∈ X, β y x = 1}
     add_mem' := fun {a b} ha hb x hx => by rw [h2, ha x hx, hb x hx, one_mul]
     zero_mem' := fun x _ => hz x
     smul_mem' := fun c a ha x hx => by rw [h3]; exact ha _ (X.smul_mem _ hx) }, fun _ => Iff.rfl⟩
end GlobalTheory.HermGauss
