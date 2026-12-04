-- Prove2me | Theorems.hex_17.hex_3e.Thm_GlobalTheory_HWL_FixedBasis_exists_fixed
-- name    : GlobalTheory.HWL.FixedBasis.exists_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:46.602055+00:00
-- url     : https://prove2.me/theorems/173e0123-616a-51fc-9225-4b6274cf4b05
-- title:
--   Fixed Basis: exists fixed
-- statement:
--   The Fixed Basis construction uses the exists fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L29-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L29-L82

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {H R M : Type} [Group H] [CommRing R] [AddCommGroup M] [Module R M]

theorem GlobalTheory.HWL.FixedBasis.exists_fixed (σ : H → R → R) (τ : H → M →+ M) (hmul : ∀ g h x, τ (g * h) x = τ g (τ h x))
    (hsm : ∀ g c x, τ g (c • x) = σ g c • τ g x)
    (J : ℕ → Submodule R M) (hJ : ∀ n g, ∀ x ∈ J n, τ g x ∈ J n)
    (hcomp : ∀ f : ℕ → M, (∀ n, f (n + 1) - f n ∈ J n) → ∃ L, ∀ n, f n - L ∈ J n)
    (hsep : ∀ x, (∀ n, x ∈ J n) → x = 0)
    (𝒩 : Set (Subgroup H)) (hnorm : ∀ N ∈ 𝒩, N.Normal)
    (hdir : ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, ∃ N'' ∈ 𝒩, N'' ≤ N ∧ N'' ≤ N')
    (htr : ∀ N ∈ 𝒩, ∃ (_ : Fintype (H ⧸ N)) (b : R), (∀ ν ∈ N, σ ν b = b) ∧
      ∑ q : H ⧸ N, σ q.out b = 1)
    (x₀ : M) (hx₀ : ∀ m, ∃ N ∈ 𝒩, ∀ ν ∈ N, τ ν x₀ - x₀ ∈ J m)
    (N₀ : Subgroup H) (hN₀ : N₀ ∈ 𝒩) [Fintype (H ⧸ N₀)] (h₀ : ∀ ν ∈ N₀, τ ν x₀ - x₀ ∈ J 0)
    (y : R) (hy : ∀ ν ∈ N₀, σ ν y = y) :
    ∃ x, (∀ h, τ h x = x) ∧ ∑ q : H ⧸ N₀, σ q.out y • τ q.out x₀ - x ∈ J 0 := by sorry
