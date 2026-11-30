-- Prove2me | Theorems.hex_1a.hex_84.Thm_CasiniHuerta_Geometry_two_dim_entropy
-- name    : CasiniHuerta.Geometry.two_dim_entropy
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:32.070294+00:00
-- url     : https://prove2.me/theorems/1a842428-f29b-4aa6-806f-cc93a8e62f6b
-- title:
--   Eq. (30) — in two dimensions $H$ is the single-interval entropy and (27) reproduces the Hubeny–Rangamani formula (4)
-- statement:
--   Work in two space-time dimensions, with $H$ continuous on $(0,\infty)$. For a finite union $X$ of open intervals let $S_\epsilon(X) = \tfrac12 I(X,-X_\epsilon)$ be the entropy with cutoff (29), where $I$ is the two-dimensional boundary form (27): a sum over endpoints with normals $-1$ at left and $+1$ at right endpoints. Then:
--
--   1. for a single interval, $S_\epsilon((a,b)) = H(b-a+\epsilon) - H(\epsilon)$ for every $\epsilon>0$: $H$ is the single-interval entropy $S_1$ up to an additive constant (30);
--   2. if $H$ is differentiable on $(0,\infty)$ and $S_1 = H + k$ on $(0,\infty)$, then (24) with $D=2$ holds exactly when $C(l) = l\,S_1'(l)$;
--   3. for every finite union $X$ of open intervals with disjoint closures,
--   $$S_\epsilon(X) - S_{\rm HR}[S_1^\epsilon](X)\ \longrightarrow\ 0\qquad(\epsilon\to0^+),$$
--   where $S_1^\epsilon(l) = S_\epsilon((0,l))$ and $S_{\rm HR}$ is the Hubeny–Rangamani formula (4).
--
--   So in two dimensions extensivity is equivalent to the Hubeny–Rangamani form of the entropy, and $C'\le0$ is the entanglement-entropy $c$-theorem.
--
--   Differences from the source:
--   - reading: H(l) = S₁(l) (plus an arbitrary additive constant) → S_ε((a, b)) = H(b − a + ε) − H(ε); reason: the single-interval entropy obtained from (29) and (27) is H up to the cutoff-dependent constant −H(ε)
--   - reading: using (30) in (27) gives the multicomponent entropy (4) → S_ε(X) − S_HR[S₁^ε](X) → 0 as ε → 0⁺ with S₁^ε the cutoff single-interval entropy; reason: both sides diverge as ε → 0; the paper's identity is the agreement of their expansions up to terms vanishing with the cutoff
--   - encoding: finite unions of disjoint intervals; H unspecified → intervals with disjoint closures; H continuous on (0, ∞); reason: −X_ε needs a gap between intervals; touching intervals have no cutoff complement of this form
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 6 (PDF 6), Section 4.1, Eq. (30) and the following paragraph

import Mathlib
import Definitions.hex_ab.hex_42.Def_CasiniHuerta_Entropy_IntervalFamily
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction
import Definitions.hex_f4.hex_f6.Def_CasiniHuerta_Geometry_TwoDim

open Filter Topology CasiniHuerta.Entropy CasiniHuerta.Current

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (30) and Section 4.1, p. 6 (PDF 6). Two space-time dimensions, `H`
continuous on `(0, ∞)`, entropy `S_ε(X) = (1/2) I(X, -X_ε)` (29) computed with the boundary form
(27) (endpoints with normals `±1`):
1. for a single interval, `S_ε((a, b)) = H(b - a + ε) - H(ε)`: `H` is the single-interval
   entropy `S₁` up to a cutoff-dependent additive constant (30);
2. if `H` is differentiable on `(0, ∞)` and `S₁ = H + k`, then (24) with `D = 2` reads
   `C(l) = l S₁'(l)`;
3. for every finite union `X` of open intervals with disjoint closures,
   `S_ε(X) - S_HR[S₁^ε](X) → 0` as `ε → 0⁺`, where `S₁^ε(l) = S_ε((0, l))` and `S_HR` is the
   Hubeny–Rangamani formula (4): the extensive entropy coincides with (4). -/
theorem two_dim_entropy (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Ioi 0)) :
    (∀ a b ε : ℝ, a < b → 0 < ε →
      intervalCutoffEntropy H {(a, b)} ε = H (b - a + ε) - H ε) ∧
    (∀ (S₁ : ℝ → ℝ) (k : ℝ), (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) →
      (∀ l : ℝ, 0 < l → S₁ l = H l + k) →
      ∀ C : ℝ → ℝ, (IsHFor 2 C H ↔ ∀ l : ℝ, 0 < l → C l = l * deriv S₁ l)) ∧
    (∀ X : Finset (ℝ × ℝ), IsSeparatedIntervalFamily X →
      Tendsto (fun ε => intervalCutoffEntropy H X ε -
          hrEntropy (fun l => intervalCutoffEntropy H {(0, l)} ε) X)
        (𝓝[>] 0) (𝓝 0)) := by sorry

end CasiniHuerta.Geometry
