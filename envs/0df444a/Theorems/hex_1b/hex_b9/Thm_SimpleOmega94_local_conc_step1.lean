-- Prove2me | Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
-- name    : SimpleOmega94.local_conc_step1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T14:07:13.211292+00:00
-- url     : https://prove2.me/theorems/1bb9fbd1-a291-5ecc-b064-907183cc389e
-- title:
--   Seam transposition over Z and Pfaffian algebra toolkit (Lemma 7.5, Step 1)
-- statement:
--   **Lemma 7.5 — Step 1 (Seam transposition over $\mathbb{Z}$ and Pfaffian algebra toolkit):**
--
--   Let $I_{e'}^{e, \bar{e}} : V_e \otimes V_{\bar{e}} \to V_{e'}$ be the integral two-point Cauchy-pairing fusion coefficients (`Classical.choose cauchy_cluster_fusion`) on odd-part strict partitions (`StrictPart`).
--
--   1. **Integral seam transposition:** There exists a triangular integral shift operator $S_j : V_{\bar{e}} \to V_j$ ($0 \le j \le \bar{e}$, induced by the coordinate inversion $V = 1/U$ acting at $1$ via $\psi_n \mapsto (-1)^n \sum_{f=0}^n \binom{n}{f}\psi_f$) such that over $\mathbb{Z}$:
--      - *(1-species)* For all $e, e', g \in \mathbb{N}$ and $a \in \mathrm{StrictPart}(e)$, $x \in \mathrm{StrictPart}(g)$, $b \in \mathrm{StrictPart}(e')$,
--        \[
--          \bigl[I_{e'}^{e, g}(a, x)\bigr]_b \;=\; (-1)^{|x|(|x|+1)/2} \sum_{j=0}^{g} \sum_{y \in \mathrm{StrictPart}(j)} (S_j)_{x, y}\,\bigl[I_e^{e', j}(b, y)\bigr]_a.
--        \]
--      - *($r$-species Kronecker lift)* The identical seam transposition identity holds on the $r$-fold tensor power $\Lambda^{\otimes r} = \bigoplus_e V_e^{(r)}$ for all $r \ge 0$, with product sign $\prod_{s=1}^r (-1)^{|x_s|(|x_s|+1)/2}$ and product shift $\prod_{s=1}^r (S_{j_s})_{x_s, y_s}$.
--
--   2. **Characteristic-free Pfaffian identities:** For every commutative ring $R$ and skew-symmetric pairing $M$, `pfaffianList M` vanishes on odd-length lists and lists with duplicate entries, commutes with ring homomorphisms $\varphi : R \to S$, is multilinear in linear combinations of generators, transforms by $(-1)^{|u||v|}$ under block swap $u \mathbin{+\!+} v \mapsto v \mathbin{+\!+} u$, and transforms by $\operatorname{sgn}(\sigma)$ under permutations $\sigma \in S_n$.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 1 (Seam transposition over `ℤ` + Pfaffian algebra toolkit):**
For `twoPt := Classical.choose cauchy_cluster_fusion`, there exists an integral triangular
seam-shift operator `seamShiftZ : ∀ g j, StrictPart g → StrictPart j → ℤ` satisfying the
exact seam transposition identity over `ℤ` (both `1`-species and `r`-species Kronecker lift),
together with the characteristic-free Pfaffian identities used in Steps 2–3. -/
theorem local_conc_step1 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    (∃ seamShiftZ : ∀ (g j : ℕ), StrictPart g → StrictPart j → ℤ,
      -- (1a) `1`-species seam transposition over `ℤ`
      (∀ (e e' g : ℕ) (a : StrictPart e) (x : StrictPart g) (b : StrictPart e'),
        twoPt e' g e a x b =
          (-1 : ℤ) ^ (x.1.card * (x.1.card + 1) / 2) *
            ∑ j : Fin (g + 1), ∑ y : StrictPart j.1,
              seamShiftZ g j.1 x y * twoPt e j.1 e' b y a) ∧
      -- (1b) `r`-species seam transposition over `ℤ`
      (∀ (r e e' g : ℕ) (a : StrictPartPow r e) (x : StrictPartPow r g) (b : StrictPartPow r e'),
        (∏ sp : Fin r,
            twoPt (∑ i ∈ b.1 sp, (2 * i + 1)) (∑ i ∈ x.1 sp, (2 * i + 1))
              (∑ i ∈ a.1 sp, (2 * i + 1)) ⟨a.1 sp, rfl⟩ ⟨x.1 sp, rfl⟩ ⟨b.1 sp, rfl⟩) =
          (∏ sp : Fin r, (-1 : ℤ) ^ ((x.1 sp).card * ((x.1 sp).card + 1) / 2)) *
            ∑ j : Fin (g + 1), ∑ y : StrictPartPow r j.1,
              (∏ sp : Fin r,
                  seamShiftZ (∑ i ∈ x.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    ⟨x.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩) *
              (∏ sp : Fin r,
                  twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    (∑ i ∈ b.1 sp, (2 * i + 1)) ⟨b.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩))) ∧
    -- (2a) Odd-length Pfaffian vanishing
    (∀ {α R : Type} [CommRing R] (M : α → α → R) (l : List α),
      l.length % 2 = 1 → pfaffianList M l = 0) ∧
    -- (2b) Ring homomorphism compatibility
    (∀ {α R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : α → α → R) (l : List α),
      φ (pfaffianList M l) = pfaffianList (fun x y => φ (M x y)) l) ∧
    -- (2c) Multilinearity of `pfaffianList`
    (∀ {β R : Type} [CommRing R] [Fintype β] (M : β → β → R) (n : ℕ) (c : Fin n → β → R),
      pfaffianList (fun i j : Fin n => ∑ a : β, ∑ b : β, c i a * c j b * M a b)
        (List.finRange n) =
      ∑ f : Fin n → β, (∏ i : Fin n, c i (f i)) * pfaffianList M (List.ofFn f)) ∧
    -- (2d) Swapping two blocks
    (∀ {α R : Type} [CommRing R] (M : α → α → R),
      (∀ x y, M y x = - M x y) →
      ∀ (u v : List α),
        pfaffianList M (u ++ v) = (-1 : R) ^ (u.length * v.length) * pfaffianList M (v ++ u)) ∧
    -- (2e) Duplicate elements vanish
    (∀ {α R : Type} [CommRing R] (M : α → α → R),
      (∀ x, M x x = 0) → (∀ x y, M y x = - M x y) →
      ∀ {n : ℕ} (f : Fin n → α) {i j : Fin n}, i ≠ j → f i = f j →
        pfaffianList M (List.ofFn f) = 0) ∧
    -- (2f) Permutation parity
    (∀ {α R : Type} [CommRing R] (M : α → α → R),
      (∀ x y, M y x = - M x y) →
      ∀ {n : ℕ} (v : Fin n → α) (σ : Equiv.Perm (Fin n)),
        pfaffianList M (List.ofFn (v ∘ σ)) =
          (Equiv.Perm.sign σ : R) * pfaffianList M (List.ofFn v)) := by
  sorry

end SimpleOmega94
