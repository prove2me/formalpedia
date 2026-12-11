-- Prove2me | Theorems.hex_14.hex_2d.Thm_QuantumAllostery_T19_Kstar_Keff_bounds
-- name    : QuantumAllostery.T19_Kstar_Keff_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:12:02.528938+00:00
-- url     : https://prove2.me/theorems/142defd3-9b42-5d87-a614-ec77986a5ce9
-- title:
--   T19 Kstar Keff bounds: T19: Strict monotonicity of K_eff(gp) = K*(gr + gp)/(K*gr + gp) from 1 (at gp=0) to K (as gp->inf) for K >= 2:
-- statement:
--   T19: Strict monotonicity of K_eff(gp) = K*(gr + gp)/(K*gr + gp) from 1 (at gp=0) to K (as gp->inf) for K >= 2:
--       For K >= 2, gr > 0, gp > 0: K*gr + gp < K*(gr + gp) < K*(K*gr + gp)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumAllostery.T19_Kstar_Keff_bounds` from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L227-L242

theorem QuantumAllostery.T19_Kstar_Keff_bounds (K gr gp : Int) (hK : 2 ≤ K) (hgr : 0 < gr) (hgp : 0 < gp) :
    K * gr + gp < K * (gr + gp) ∧ K * (gr + gp) < K * (K * gr + gp) := by sorry
