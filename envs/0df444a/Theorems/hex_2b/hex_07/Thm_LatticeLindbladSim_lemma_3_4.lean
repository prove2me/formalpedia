-- Prove2me | Theorems.hex_2b.hex_07.Thm_LatticeLindbladSim_lemma_3_4
-- name    : LatticeLindbladSim.lemma_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:38.324268+00:00
-- url     : https://prove2.me/theorems/2b0791e7-c5a3-5bcb-8035-c44ceb8b6aa8
-- title:
--   Lemma 3.4 — input–output commutator [a(τ), U_A(t,s)] = −i I_A(e) Θ_{t,s}(τ) U_A(t,τ) L U_A(τ,s), in smeared form
-- statement:
--   Let $\mathcal L$ obey Eqs. (1)–(2) and let $U_A(t,s)$ be the dilated propagators of Eq. (11). For every edge set $A$, jump $(\alpha,e)$ and times $t\neq s$, $[a_{\alpha,e}(\tau),U_A(t,s)]=-iI_A(e)\Theta_{t,s}(\tau)U_A(t,\tau)L_{\alpha,e}U_A(\tau,s)$ with $\Theta_{t,s}$ of Eq. (15), as operator-valued distributions in $\tau$: for every $f\in L^2(\mathbb R)$ and $a(f)=\int\overline{f(\tau)}a_{\alpha,e}(\tau)d\tau$, between exponential vectors $w\otimes e(k)$ and $u\otimes e(g)$,
--   $\langle w\otimes e(k),a(f)U_A(t,s)\,u\otimes e(g)\rangle$ — the derivative at $0$ of $\varepsilon\mapsto\langle w\otimes e(k+\varepsilon f\delta_{(e,\alpha)}),U_A(t,s)\,u\otimes e(g)\rangle$ — equals $\langle f,g_{(e,\alpha)}\rangle\langle w\otimes e(k),U_A(t,s)\,u\otimes e(g)\rangle-iI_A(e)\int\overline{f(\tau)}\Theta_{t,s}(\tau)\langle w\otimes e(k),U_A(t,\tau)L_{\alpha,e}U_A(\tau,s)\,u\otimes e(g)\rangle d\tau$, the integrand being integrable.
--
--   Differences from the source:
--   - reading: the pointwise identity [a_{α,e}(τ), U_A(t,s)] = … for every τ, with Θ = ±1/2 at the endpoints (symmetric δ, Eq. (6)) → the identity smeared against every f ∈ L²(ℝ), between exponential vectors (HasDerivAt form); the endpoint values of Θ have measure zero; reason: a(τ) is an operator-valued distribution and has no pointwise meaning; the smeared form is the rigorous content, and the planner's brief prescribes it
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma 3.4, p. 7

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace LatticeLindbladSim

/-- **Lemma 3.4** (arXiv:2609.36203v1, p. 7), input–output commutator, in smeared form.
For every edge set `A`, jump `(x, α)` and times `t ≠ s`,
`[a_{α,x}(τ), U_A(t,s)] = −i I_A(x) Θ_{t,s}(τ) U_A(t,τ) L_{α,x} U_A(τ,s)` as operator-valued
distributions in `τ`: for every `f ∈ L²(ℝ)` and all exponential vectors,
`⟨w ⊗ e(k), a(f) U_A(t,s) (u ⊗ e(g))⟩` (the derivative of `ε ↦ ⟨w ⊗ e(k + ε f δ_{(x,α)}), U_A(t,s)(u ⊗ e(g))⟩`
at `0`) equals `⟨w ⊗ e(k), U_A(t,s) a(f) (u ⊗ e(g))⟩ = ⟨f, g_{(x,α)}⟩ ⟨w ⊗ e(k), U_A(t,s)(u ⊗ e(g))⟩`
plus `−i I_A(x) ∫ conj(f(τ)) Θ_{t,s}(τ) ⟨w ⊗ e(k), U_A(t,τ) L_{α,x} U_A(τ,s)(u ⊗ e(g))⟩ dτ` (the integrand
is integrable). -/
theorem lemma_3_4 (d n : ℕ) (D : LindbladData n d) (hD : D.Admissible)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : TestFn (Field n d) → F) (he : IsFockRealization e)
    (U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F))
    (hU : IsHPFamily D e U)
    (A : Finset (Fin n)) (x : Fin n) (α : Fin (d ^ 4 - 1)) (t s : ℝ) (hts : t ≠ s)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (k g : TestFn (Field n d)) (w u : Sys (n + 1) d → ℂ) :
    Integrable (fun τ => conj ((f : ℝ → ℂ) τ) * (theta t s τ : ℂ) *
      ⟪prodVec w (e k),
        (U A t τ).comp ((sysOp (embedEdge x (D.L x α))).comp (U A τ s)) (prodVec u (e g))⟫_ℂ) ∧
    HasDerivAt
      (fun ε : ℝ => ⟪prodVec w (e (k + (ε : ℂ) • (Pi.single (x, α) f : TestFn (Field n d)))),
        U A t s (prodVec u (e g))⟫_ℂ)
      (⟪f, g (x, α)⟫_ℂ * ⟪prodVec w (e k), U A t s (prodVec u (e g))⟫_ℂ +
        (-Complex.I) * (if x ∈ A then 1 else 0) *
          ∫ τ, conj ((f : ℝ → ℂ) τ) * (theta t s τ : ℂ) *
            ⟪prodVec w (e k),
              (U A t τ).comp ((sysOp (embedEdge x (D.L x α))).comp (U A τ s)) (prodVec u (e g))⟫_ℂ)
      0 := by sorry

end LatticeLindbladSim
