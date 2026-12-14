-- Prove2me | Theorems.hex_02.hex_ce.Thm_SimpleOmega94_local_conc_step3
-- name    : SimpleOmega94.local_conc_step3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T16:25:11.236479+00:00
-- url     : https://prove2.me/theorems/02ce5019-24f7-5465-a0be-c2e53fe3329e
-- title:
--   Char-p Frobenius residue motion and twin-paired seam arrival over k1 (Lemma 7.5, Step 3)
-- statement:
--   **Lemma 7.5 — Step 3 (Characteristic-$p$ Frobenius Residue Motion and Twin-Paired Seam Arrival over $k_1$):**
--
--   We establish the four algebraic residue-motion identities driving Step 3 of Lemma 7.5 (Local arity concentration) over a fixed finite extension $k_1 / \mathbb{F}_p$:
--
--   1. **Constant-size field $k_1 / \mathbb{F}_p$ with nonvanishing Schur-type Pfaffians:** For every prime $p$ and $s, \nu \in \mathbb{N}$, there exists a finite extension $k_1 / \mathbb{F}_p$ of degree $[k_1 : \mathbb{F}_p] \le \log_p(s + \nu^3 2^\nu + \nu + 3) + 2$ with distinct sites $z_1, \dots, z_s, \xi_1, \dots, \xi_\nu \in k_1$ such that for every Frobenius power $P = p^{e_P}$, the images $z_i^P, \xi_\kappa^P$ remain distinct and $\operatorname{Pf}\bigl((\xi_\kappa^P - \xi_{\kappa'}^P)^{-1}\bigr)_{\kappa, \kappa' \in T} \neq 0$ for every even-cardinality subset $T \subseteq \mathrm{Fin}\,\nu$.
--   2. **Parity vanishing of integral two-point fusion:** `twoPt e' g e a x b = 0` whenever $e' + g + e$ is odd.
--   3. **Twin-paired coupled $(A, B)$ Frobenius residue motion ($H(s)$):** Over any field $K$ of characteristic $p$, for $P = p^{e_P}$, distinct punctures $\zeta_1, \dots, \zeta_m, \zeta_v$, collector $o_c \notin \mathrm{seams}$, and cutoff $L_{\mathrm{cut}} \ge 1$, there exist rational-kernel weights $w_{\mathrm{res}}(u, J) \in K$ expanding any twin-paired $(2R)$-species sphere-$A$ (at $\zeta^P$) times $(2R')$-species sphere-$B$ (at $\zeta$) insertion at $\zeta_v$ into a sum over punctures $u$ of exact algebraic two-point fusions with energy shift bounded by $J_{\max}(u) = |\mathrm{seams}|(L_{\mathrm{cut}} - 1)$ at $o_c$, $-L_{\mathrm{cut}}$ at seams, and $-1$ elsewhere, with all Grassmann signs canceling identically.
--   4. **Twin-paired seam arrival motion ($K(t)$):** Over any field $K$, using the truncated-inverse kernel $K(t)$, any arriving packet fused at a seam $e_{\mathrm{arr}} \in \mathrm{seams}$ of order $J_0$ expands directly to non-collectors ($J \le -1$), seams including bounce-back at $e_{\mathrm{arr}}$ ($J \le -L_A$), and collector $o_c$ ($J \le |\mathrm{seams}|(L_A - 1)$), with collector pole order completely independent of $J_0$.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 3 (Char-`p` Frobenius residue motion + twin-paired seam arrival over `k₁`):**
Exports the four algebraic building blocks for Step 3 of `local_arity_concentration`:
- **(3a)** A fixed constant-size finite extension `k₁ / ZMod p` (`finrank ≤ O(ν + log s)`) with
  `s + ν` distinct sites `Fin.append z ξ` whose Schur-type Pfaffian on `ξ` (and on `ξ ^ (p ^ e_P)`
  for every `e_P`) is nonzero for every even-cardinality subset `T ⊆ Fin ν`.
- **(3b)** Parity vanishing of `twoPt := Classical.choose cauchy_cluster_fusion`:
  `twoPt e' g e a x b = 0` whenever `(e' + g + e) % 2 = 1`.
- **(3c)** Twin-paired coupled `(A, B)` Frobenius residue motion over any char-`p` field `K` using
  the explicit kernel `H(s)` (moving `(w_A, w_B)` from `ζ_v` to non-collectors `J ≤ -1`,
  seams `J ≤ -L_cut`, or collector `o_c` `J ≤ seams.card * (L_cut - 1)` with zero permutation sign).
- **(3d)** Twin-paired seam arrival motion over any field `K` using the explicit truncated-inverse
  kernel `K(t)` (moving an arriving packet `y` fused with `b` at `e_arr` of order `J_0` directly
  to non-collectors `J ≤ -1`, seams including bounce-back at `e_arr` `J ≤ -L_A`, or collector `o_c`
  `J ≤ seams.card * (L_A - 1)`, with pole order at `o_c` completely independent of `J_0` and `e'`). -/
theorem local_conc_step3 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    -- (3a) Constant-size finite extension `k₁ / ZMod p` with nonvanishing Schur-type Pfaffian on `ξ`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (s ν : ℕ),
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (z : Fin s → k₁) (ξ : Fin ν → k₁),
        Module.finrank (ZMod p) k₁ ≤ Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 2 ∧
        ∀ e_P : ℕ,
          let P := p ^ e_P
          Function.Injective (Fin.append (fun i => (z i) ^ P) (fun κ => (ξ κ) ^ P)) ∧
          ∀ T : Finset (Fin ν), T.card % 2 = 0 →
            pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ P))
              ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
    -- (3b) Parity vanishing of two-point fusion over `ℤ`
    (∀ (e' g e : ℕ) (a : StrictPart e) (x : StrictPart g) (b : StrictPart e'),
      (e' + g + e) % 2 = 1 → twoPt e' g e a x b = 0) ∧
    -- (3c) Twin-paired coupled `(A, B)` char-`p` Frobenius residue motion (kernel `H(s)`)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P m : ℕ) (ζ : Fin m → K) (_hζ : Function.Injective ζ)
        (ζ_v : K) (_hζv : ∀ u : Fin m, ζ u ≠ ζ_v)
        (o_c : Fin m) (seams : Finset (Fin m)) (_ho : o_c ∉ seams)
        (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let J_max : Fin m → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin m → ℤ → K,
        ∀ (R R' : ℕ) (E_A : Fin m → ℕ) (M_A : ℕ) (E_B : Fin m → ℕ) (M_B : ℕ)
          (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u))
          (w_A : StrictPartPow (2 * R) M_A)
          (I_B : ∀ u : Fin m, StrictPartPow (2 * R') (E_B u))
          (w_B : StrictPartPow (2 * R') M_B),
          (∀ (u : Fin m) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ w_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ (u : Fin m) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R',
            (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ P) (ζ_v ^ P)))
              (cauchyVerts
                (m := fun w => Fin.lastCases (∑ i ∈ w_A.1 sp, (2 * i + 1))
                  (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w)
                (fun w => Fin.lastCases
                  (motive := fun w => StrictPart (Fin.lastCases
                    (∑ i ∈ w_A.1 sp, (2 * i + 1))
                    (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w))
                  ⟨w_A.1 sp, by simp⟩ (fun u => ⟨(I_A u).1 sp, by simp⟩) w))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
              (cauchyVerts
                (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1))
                  (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
                (fun w => Fin.lastCases
                  (motive := fun w => StrictPart (Fin.lastCases
                    (∑ i ∈ w_B.1 sp', (2 * i + 1))
                    (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
                  ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) =
          ∑ u : Fin m,
            let B_cap : ℕ := Int.toNat ((P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u)
            ∑ E'_A : Fin (B_cap / P + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_A.1 + E'_B.1 : ℤ) ≤
                      (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u ∧
                   (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + M_A) + E_B u + M_B) % 2 then
                  w_res u (((P * E'_A.1 + E'_B.1 : ℤ) -
                    (P * (E_A u + M_A) + E_B u + M_B : ℤ)) / 2) *
                  (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                    if ∀ r : Fin R,
                        (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp : Fin (2 * R),
                        (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                          (∑ i ∈ w_A.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                          ⟨(I_A u).1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin (2 * R),
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                              else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                              else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                    else 0) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ w_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                    else 0)
                else 0) ∧
    -- (3d) Twin-paired seam arrival motion (kernel `K(t)`) over any field `K`
    (∀ (K : Type) [Field K] (m : ℕ) (t : Fin m → K) (_ht : Function.Injective t)
        (e_arr o_c : Fin m) (_hne : o_c ≠ e_arr)
        (seams : Finset (Fin m)) (_he : e_arr ∈ seams) (_ho : o_c ∉ seams)
        (L_A : ℕ) (_hL : 1 ≤ L_A) (J_0 : ℕ),
      let J_max_arr : Fin m → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin m → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin m → ℕ) (M_y : ℕ)
          (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u))
          (y : StrictPartPow (2 * R) M_y),
          (∀ (u : Fin m) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          let E_old : ℕ := E_A e_arr + M_y + 2 * J_0
          (∑ a : StrictPartPow (2 * R) E_old,
            (∏ sp : Fin (2 * R),
              (twoPt (∑ i ∈ a.1 sp, (2 * i + 1))
                (∑ i ∈ y.1 sp, (2 * i + 1))
                (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin (2 * R),
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
          ∑ u : Fin m,
            let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
            ∑ E'_A : Fin (B_cap + 1),
              if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
                 E'_A.1 % 2 = (E_A u + M_y) % 2 then
                w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
                (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                  if ∀ r : Fin R,
                      (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp : Fin (2 * R),
                      (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                        (∑ i ∈ y.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                        ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin (2 * R),
                      pfaffianList (cauchyPairEntry t)
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                            else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                  else 0)
              else 0) := by
  sorry

end SimpleOmega94
