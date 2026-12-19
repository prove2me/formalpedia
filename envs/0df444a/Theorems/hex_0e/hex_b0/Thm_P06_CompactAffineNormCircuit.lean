-- Prove2me | Theorems.hex_0e.hex_b0.Thm_P06_CompactAffineNormCircuit
-- name    : P06_CompactAffineNormCircuit
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T18:15:21.321527+00:00
-- url     : https://prove2.me/theorems/0eb0d463-1383-581e-95aa-b67e3b3bd05d
-- title:
--   A shared-node F₂ circuit computes the affine norm
-- statement:
--   For every finite extension E of F₂ and every basis indexed by Fin (n+1), there is an explicitly specified shared-node ordered DAG over F₂ on exactly Fin n inputs whose polynomial semantics, mapped into E, equals the affine norm polynomial. Its node count is at most (1+(n+1)(3+4(n+1))) times e + e(3+6e²), where e = [E:F₂]. The degree-dependent factor is cubic. The normalized basis uses noncomputable choice, so no uniform algorithmic constructibility is claimed. This proves compactness of the affine norm polynomial circuit only; it does not give a compact circuit for the complete optimal-degree certificate S.
-- source:
--   Composition of the affine-product source DAG and the finite-coordinate translation, with scalar coordinate inputs and literal constant coefficients.

import Definitions.hex_53.hex_6d.Def_P06_CompactAffineNormCircuitModel

theorem P06_CompactAffineNormCircuit {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ} (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) : ∃ c : P06TwoTreeCircuit.FiniteDAG (Fin n) (ZMod 2), MvPolynomial.map (algebraMap (ZMod 2) E) (c.eval (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) MvPolynomial.X) = P06AffineDescent.normPolynomial b ∧ c.size ≤ (1 + (n + 1) * (3 + 4 * (n + 1))) * (Module.finrank (ZMod 2) E + Module.finrank (ZMod 2) E * (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) := by sorry
