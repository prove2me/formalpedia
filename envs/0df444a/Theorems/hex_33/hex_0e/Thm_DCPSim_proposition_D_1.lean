-- Prove2me | Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1
-- name    : DCPSim.proposition_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:55.107353+00:00
-- url     : https://prove2.me/theorems/330e633e-71ba-535c-a7f3-9653dfd4e070
-- title:
--   Proposition D.1 — product, inverse, commutator and conjugation of DCP operators in normal form
-- statement:
--   For $s\in\mathbb Z_4^n$ and $M$ symmetric with zero diagonal, $D(s,M)|v\rangle=i^{\varphi_{s,M}(v)}|v\rangle$ with $\varphi_{s,M}(v)=s\cdot v+2\sum_{a<b}M_{ab}v_av_b\pmod4$ (D.4). For $g_1=\omega_8^{k_1}D(s_1,M_1)X(x_1)$, $g_2=\omega_8^{k_2}D(s_2,M_2)X(x_2)$ ($\odot$ the entrywise product, $1-2x$ computed in $\mathbb Z_4$):
--   * $g_1g_2=\omega_8^{k_1+k_2+2\varphi_{s_2,M_2}(x_1)}D(s_1+s_2\odot(1-2x_1)+2M_2x_1,M_1+M_2)X(x_1\oplus x_2)$;
--   * $g_1^{-1}=\omega_8^{-k_1+2\varphi_{-s_1,M_1}(x_1)}D((-s_1)\odot(1-2x_1)+2M_1x_1,M_1)X(x_1)$;
--   * $[[g_1,g_2]]=g_1g_2g_1^{-1}g_2^{-1}=i^cZ(z)$ with $c=\varphi_{s_2,M_2}(x_1)-\varphi_{s_1,M_1}(x_2)\pmod 4$, $z=M_2x_1+s_2\odot x_1+M_1x_2+s_1\odot x_2\pmod2$;
--   * $g_1g_2g_1^{-1}=\omega_8^{k_2+2c}D(s_2+2z,M_2)X(x_2)$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: 2φ in the exponent of ω_8, 2M x, s ⊙ x (mod 2) → 2·(φ.val) in Z_8, 2·bitCast((Mx)_i) in Z_4, (s_i.val mod 2)·x_i in F_2; reason: each product is well defined on representatives; the same numbers
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition D.1, p. 34

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition D.1, p. 34 (group operations on DCP operators). For
`s ∈ ℤ₄ⁿ` and `M` symmetric with zero diagonal, `D(s, M)|v⟩ = i^{φ_{s,M}(v)}|v⟩` with
`φ_{s,M}(v) = s·v + 2∑_{a<b} M_{ab}v_av_b (mod 4)` (D.4). For `g₁ = ω₈^{k₁}D(s₁, M₁)X(x₁)` and
`g₂ = ω₈^{k₂}D(s₂, M₂)X(x₂)` (`⊙` the entrywise product, `1 − 2x` computed in `ℤ₄`):
* product: `g₁g₂ = ω₈^{k₁+k₂+2φ_{s₂,M₂}(x₁)} D(s₁ + s₂ ⊙ (1 − 2x₁) + 2M₂x₁, M₁ + M₂) X(x₁ ⊕ x₂)`;
* inverse: `g₁⁻¹ = ω₈^{−k₁+2φ_{−s₁,M₁}(x₁)} D((−s₁) ⊙ (1 − 2x₁) + 2M₁x₁, M₁) X(x₁)`;
* commutator: `g₁g₂g₁⁻¹g₂⁻¹ = i^c Z(z)` with `c = φ_{s₂,M₂}(x₁) − φ_{s₁,M₁}(x₂) (mod 4)` and
  `z = M₂x₁ + s₂ ⊙ x₁ + M₁x₂ + s₁ ⊙ x₂ (mod 2)`;
* conjugation: `g₁g₂g₁⁻¹ = ω₈^{k₂+2c} D(s₂ + 2z, M₂) X(x₂)`. -/
theorem proposition_D_1 {n : ℕ} :
    (∀ (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M → ∀ v : Bits n,
      (Dsm s M).mulVec (ket v) = (Complex.I ^ (phiSM s M v).val) • ket v) ∧
    ∀ (k₁ k₂ : ZMod 8) (s₁ s₂ : Fin n → ZMod 4) (M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2))
      (x₁ x₂ : Bits n), IsSymZD M₁ → IsSymZD M₂ →
      nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ =
          nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ x₁).val : ZMod 8))
            (fun i => s₁ i + s₂ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₂.mulVec x₁) i))
            (M₁ + M₂) (x₁ + x₂) ∧
      (nfOp k₁ s₁ M₁ x₁)⁻¹ =
          nfOp (-k₁ + 2 * ((phiSM (-s₁) M₁ x₁).val : ZMod 8))
            (fun i => -s₁ i * (1 - 2 * bitCast (x₁ i)) + 2 * bitCast ((M₁.mulVec x₁) i))
            M₁ x₁ ∧
      (let c : ZMod 4 := phiSM s₂ M₂ x₁ - phiSM s₁ M₁ x₂
       let z : Bits n := fun i => (M₂.mulVec x₁) i + (((s₂ i).val : ℕ) : ZMod 2) * x₁ i +
         (M₁.mulVec x₂) i + (((s₁ i).val : ℕ) : ZMod 2) * x₂ i
       nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹ * (nfOp k₂ s₂ M₂ x₂)⁻¹ =
           (Complex.I ^ c.val) • Zs z ∧
         nfOp k₁ s₁ M₁ x₁ * nfOp k₂ s₂ M₂ x₂ * (nfOp k₁ s₁ M₁ x₁)⁻¹ =
           nfOp (k₂ + 2 * (c.val : ZMod 8)) (fun i => s₂ i + 2 * bitCast (z i)) M₂ x₂) := by sorry

end DCPSim
