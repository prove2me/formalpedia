-- Prove2me | Theorems.hex_03.hex_d2.Thm_SimpleOmega94_price_extension_amalgamation
-- name    : SimpleOmega94.price_extension_amalgamation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T11:05:40.462586+00:00
-- url     : https://prove2.me/theorems/03d26b25-8593-5661-9bbd-72c3f01ac49f
-- title:
--   Extension and amalgamation of prices (Theorem 3.1)
-- statement:
--   Let $K$ be a field, $d \ge 2$, $m \ge 0$, and let $P$ be a price on $d$ sites over $K$ (either the degenerate zero price of scale $0$ or a positive-scale price of scale $D > 0$). An *extension* $P_{\mathrm{ext}}$ of $P$ to $d + m$ sites is a price on $d + m$ sites agreeing with $P$ on all nonzero tensors supported on the first $d$ sites; for any nonzero tensor $T$ on $d + m$ sites, its lower extension functional is
--   \[
--     \beta_P(T) \;:=\; \sup_{n \ge 1,\; \xi} \frac{1}{n} P\bigl(\xi(T^{\otimes n})\bigr),
--   \]
--   where $\xi$ ranges over linear-functional closures on the last $m$ sites with $\xi(T^{\otimes n}) \neq 0$. Prove the following extension and amalgamation theorem (Theorem 3.1):
--
--   1. **Product characterization:** For any family $(T_i)_{i \in I}$ of nonzero tensors on $d + m$ sites and real bounds $(h_i)_{i \in I}$, there exists an extension $P_{\mathrm{ext}}$ of $P$ of the same scale as $P$ satisfying $P_{\mathrm{ext}}(T_i) \le h_i$ for all $i \in I$ if and only if
--   \[
--     \beta_P\Bigl(\bigotimes_{r=1}^k T_{i_r}\Bigr) \;\le\; \sum_{r=1}^k h_{i_r}
--   \]
--   for every finite nonempty list $i_1, \dots, i_k \in I$.
--   2. **Exact attainment and convex domination:** For every nonzero tensor $T$ on $d + m$ sites, $\min_{P_{\mathrm{ext}}} P_{\mathrm{ext}}(T) = \beta_P(T)$, attained by a same-scale extension $P_{\mathrm{ext}}$. Moreover, any finite nonnegative linear combination $\sum_{e=1}^k w_e P_e$ of prices on $d + m$ sites that dominates $P$ on the first $d$ sites dominates a same-scale extension $P_{\mathrm{ext}}$ of $P$ on all nonzero tensors on $d + m$ sites.
--   3. **Amalgamation:** If prices $P_1$ on $d + a$ sites and $P_2$ on $d + b$ sites both extend $P$ on the first $d$ sites, then there exists a price $Q$ on $d + a + b$ sites of the same scale as $P_1$ that extends $P_1$ on the first $d + a$ sites and satisfies $Q(f_{2*} X) \le P_2(X)$ on all nonzero tensors $X$ supported on the first $d$ and last $b$ sites.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace

set_option autoImplicit false

open BigOperators

namespace SimpleOmega94

/-- **Theorem 3.1 (Extension and amalgamation of prices):**
Let `P` be a price on `d ≥ 2` sites over a field `K`.
(0) *Main extension characterization:* For any family of nonzero tensors `T : ι → MME.TensorObj K (d + m)`
    and real bounds `h : ι → ℝ`, there exists an extension `P_ext` of `P` to `d + m` sites of scale
    `P.scale` satisfying `P_ext.eval (T i) ≤ h i` for all `i : ι` if and only if every nonempty
    finite Kronecker product `T (idx 0) ⊗ ⋯ ⊗ T (idx (k - 1))` obeys
    `P.betaLower (...) ≤ ∑ r : Fin k, h (idx r)`.
(1a) *Minimal extension:* For every nonzero `T` on `d + m` sites, `P.betaLower T` is attained by a
    scale-`P.scale` extension of `P`, and every extension of `P` (of any scale) bounds `P.betaLower T`
    from above.
(1b) *Convex/nonnegative combinations:* Any finite nonnegative combination `∑ e, w e * (P_e e).eval X`
    of prices on `d + m` sites dominating `P` on the first `d` sites dominates a scale-`P.scale`
    extension of `P` on all nonzero tensors.
(2) *Amalgamation:* Given `P1` on `d + a` sites and `P2` on `d + b` sites (of any scales) both
    extending `P` on the first `d` sites, there exists `Q` on `d + a + b` sites of scale `P1.scale`
    extending `P1` on the first `d + a` sites and satisfying `Q.eval (relabelObj K f2 X) ≤ P2.eval X`
    for all nonzero `X` on `d + b` sites. -/
theorem price_extension_amalgamation :
    -- (0) Main extension characterization
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        {ι : Type} (T : ι → MME.TensorObj K (d + m)) (h : ι → ℝ),
      (∀ i : ι, (T i).t ≠ 0) →
      ((∃ P_ext : Price K (d + m) (by omega),
          P_ext.scale = P.scale ∧ P.Extends P_ext ∧ ∀ i : ι, P_ext.eval (T i) ≤ h i) ↔
        (∀ (k : ℕ), 0 < k → ∀ (idx : Fin k → ι),
          P.betaLower
            (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (T (idx r))) MME.TensorObj.oneObj) ≤
            ∑ r : Fin k, h (idx r)))) ∧
    -- (1a) Attainment of `betaLower` and universal lower bound for extensions
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        (T : MME.TensorObj K (d + m)),
      T.t ≠ 0 →
      (∃ P_ext : Price K (d + m) (by omega),
        P_ext.scale = P.scale ∧ P.Extends P_ext ∧ P_ext.eval T = P.betaLower T) ∧
      (∀ P_ext : Price K (d + m) (by omega), P.Extends P_ext → P.betaLower T ≤ P_ext.eval T)) ∧
    -- (1b) Finite nonnegative combinations dominating `P` on `d` sites dominate an extension
    (∀ (K : Type) [Field K] {d m k : ℕ} (hd : 1 < d) (P : Price K d hd)
        (w : Fin k → ℝ) (P_e : Fin k → Price K (d + m) (by omega)),
      (∀ e : Fin k, 0 ≤ w e) →
      (∀ X : MME.TensorObj K d, X.t ≠ 0 →
        P.eval X ≤ ∑ e : Fin k, w e * (P_e e).eval (relabelObj K (Fin.castAdd m) X)) →
      ∃ P_ext : Price K (d + m) (by omega),
        P_ext.scale = P.scale ∧ P.Extends P_ext ∧
        ∀ X : MME.TensorObj K (d + m), X.t ≠ 0 →
          P_ext.eval X ≤ ∑ e : Fin k, w e * (P_e e).eval X) ∧
    -- (2) Amalgamation of prices `P1` on `d + a` sites and `P2` on `d + b` sites over `d` sites
    (∀ (K : Type) [Field K] {d a b : ℕ} (hd : 1 < d) (P : Price K d hd)
        (P1 : Price K (d + a) (by omega)) (P2 : Price K (d + b) (by omega)),
      P.Extends P1 → P.Extends P2 →
      let f2 : Fin (d + b) → Fin (d + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
      ∃ Q : Price K (d + a + b) (by omega),
        Q.scale = P1.scale ∧ P1.Extends Q ∧
        ∀ X : MME.TensorObj K (d + b), X.t ≠ 0 →
          Q.eval (relabelObj K f2 X) ≤ P2.eval X) := by
  sorry

end SimpleOmega94
