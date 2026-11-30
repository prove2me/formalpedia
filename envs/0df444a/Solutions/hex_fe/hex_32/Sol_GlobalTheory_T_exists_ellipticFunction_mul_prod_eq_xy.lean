-- Prove2me | solution 1 for GlobalTheory.T.exists_ellipticFunction_mul_prod_eq_xy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:49.448384+00:00
-- url     : https://prove2.me/submissions/89ceaedb-21a8-4dea-8314-2bb8992af0cf

import Mathlib
import Definitions.hex_b8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXy
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_5f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXyStatement
import Theorems.hex_44.hex_f9.Thm_GlobalTheory_EllipticModel_exists_mul_prod_eq_xy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (φ : ℂ → ℂ), M.Ok → Ell M.L φ → ∃ (m : ℕ) (P : Fin m → ℂ) (A B : Polynomial ℂ), (∀ i, P i ∉ M.L.lattice ∧ meromorphicOrderAt φ (P i) < 0) ∧ ∀ z₀ : ℂ, ∀ᶠ z in 𝓝[≠] z₀, φ z * (∏ i, (Polynomial.X - Polynomial.C (M.x (P i)))).eval (M.x z) = A.eval (M.x z) + B.eval (M.x z) * M.y z := by
  first | exact @GlobalTheory.EllipticModel.exists_mul_prod_eq_xy | exact GlobalTheory.EllipticModel.exists_mul_prod_eq_xy | (intros; apply GlobalTheory.EllipticModel.exists_mul_prod_eq_xy <;> assumption)
end _root_.GlobalTheory.T
