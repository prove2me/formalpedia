-- Prove2me | Theorems.hex_09.hex_9e.Thm_GongMSD_gate_packaging
-- name    : GongMSD.gate_packaging
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:29.799963+00:00
-- url     : https://prove2.me/theorems/099e4135-6a29-51e8-bb48-f3119f63e71f
-- title:
--   Eq. (66), Fig. 5 (corrected: $\mathbb F_8$ case up to Clifford equivalence) — $CS$ on an $\mathbb F_4$ qudit; $U_7^\beta$ as CCZ and $\mathrm{TOF}^\#$
-- statement:
--   (1) Over $\mathbb F_4$ in the self-dual basis $(\omega,\omega^2)$, $CS|\gamma\rangle=i^{\mathrm{tr}(\gamma\omega)\mathrm{tr}(\gamma\omega^2)}|\gamma\rangle=i^{\gamma^3-\mathrm{tr}(\gamma)}|\gamma\rangle$ with the subtraction in $\mathbb Z_4$ (Eq. (66)). (2) Over $\mathbb F_8$, $U_7^\beta=I$ if $\mathrm{tr}\beta=0$, and $U_7^\beta$ is Clifford equivalent to $\mathrm{CCZ}$ on the three qubits if $\mathrm{tr}\beta\ne0$. (3) Over $\mathbb F_{16}$, every $U_7^\beta$, $\beta\ne0$, is Clifford equivalent to a single $\mathrm{CCZ}$ ($\mathrm{CCZ}\otimes I$). (4) Over $\mathbb F_{32}$, every $U_7^\beta$, $\beta\ne0$, is Clifford equivalent to $\mathrm{TOF}^\#$. Every basis $B$.
--
--   Differences from the source:
--   - correction: p. 23: "all $U_7^\beta$ where $\mathrm{tr}(\beta)=1$ are the same gate, namely a CCZ gate supported on the three qubits" → $U_7^\beta$ is Clifford equivalent to $\mathrm{CCZ}$; reason: for $\mathrm{tr}\beta=1$, $U_7^\beta=(-1)^{[\gamma\ne0]}$ (the norm gate, Eq. (58)) $=-X^{\otimes3}\mathrm{CCZ}X^{\otimes3}\ne\mathrm{CCZ}$ (e.g. at $\gamma=0$ the phase is $+1$ but at $\gamma=1$ it is $-1$ while CCZ is $+1$ there); Fig. 5's caption says "up to Clifford equivalence"; no case excluded
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Gate packaging of CS, CCZ and TOF# into single Galois-qudit gates (Eq. (66), Fig. 5), p. 32

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Gate packaging** (arXiv:2608.09727v1, Eq. (66), p. 32; Sec. 3.2.5 and Fig. 5, p. 23). (1) On
an `F_4` qudit in the self-dual basis `(ω, ω²)`, `CS` has exponent `γ³ - tr(γ)` in `Z_4`:
`tr(γω)·tr(γω²) = γ³ - tr(γ)` (mod 4). (2) Over `F_8`, `U_7^β = I` if `tr β = 0` and `U_7^β` is
Clifford equivalent to `CCZ` if `tr β ≠ 0` (corrected: it is the norm gate, `CCZ` up to Paulis and a
global phase). (3) Over `F_16`, every `U_7^β`, `β ≠ 0`, is Clifford equivalent to `CCZ ⊗ I`. (4) Over
`F_32`, every `U_7^β`, `β ≠ 0`, is Clifford equivalent to `TOF#`. Any basis `B`. -/
theorem gate_packaging :
    (∀ ω : BinField 2, ω ^ 2 = ω + 1 → ∀ γ : BinField 2,
        liftBit 4 (tr (γ * ω)) * liftBit 4 (tr (γ * ω ^ 2)) =
          liftBit 4 (toBit (γ ^ 3)) - liftBit 4 (tr γ)) ∧
      (∀ (B : Module.Basis (Fin 3) (ZMod 2) (BinField 3)) (β : BinField 3),
        (tr β = 0 → u7Gate B β = 1) ∧ (tr β ≠ 0 → CliffordEquivalent (u7Gate B β) cczGate)) ∧
      (∀ (B : Module.Basis (Fin 4) (ZMod 2) (BinField 4)) (β : BinField 4), β ≠ 0 →
        CliffordEquivalent (u7Gate B β) (signGate fun x => x 0 * x 1 * x 2)) ∧
      (∀ (B : Module.Basis (Fin 5) (ZMod 2) (BinField 5)) (β : BinField 5), β ≠ 0 →
        CliffordEquivalent (u7Gate B β) tofSharp) := by sorry

end GongMSD
