-- Prove2me | Theorems.hex_31.hex_36.Thm_Formalism_L2_Ker_lc_ten_adj
-- name    : Formalism.L2.Ker.lc_ten_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:18:30.163265+00:00
-- url     : https://prove2.me/theorems/31361ab5-ed36-5ecb-8a32-69f2691329fe
-- title:
--   Ker: lc ten adj
-- statement:
--   The Ker construction uses the lc ten adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L90-L110

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.BranchingDeterminantCap
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Ker.lc_ten_adj {n n' : ℕ} (A : ι → MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n' × Fin n') ℂ)
    (J : ι → MvPolynomial (Fin n' × Fin n') ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (V : ι → Submodule ℂ (MvPolynomial (Fin n × Fin n) ℂ)) (W : ι → Submodule ℂ (MvPolynomial (Fin n' × Fin n') ℂ))
    (a : ι → ℂ) (hadj : ∀ τ, ∀ F ∈ V τ, ∀ v ∈ W τ, fockF (A τ F) v = a τ * fockF F (J τ v))
    (x : MvPolynomial (ι × Fin n × Fin n) ℂ) (hx : x ∈ tSpan V) (y : MvPolynomial (ι × Fin n' × Fin n') ℂ)
    (hy : y ∈ tSpan W) :
    fockF (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(A τ)) x) y = (∏ τ, a τ) * fockF x (Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => ⇑(J τ)) y) := by sorry
