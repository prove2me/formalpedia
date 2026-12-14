-- Prove2me | Theorems.hex_45.hex_ca.Thm_SimpleOmega94_halving_tensor_engine
-- name    : SimpleOmega94.halving_tensor_engine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T15:50:03.081723+00:00
-- url     : https://prove2.me/theorems/45ca10b3-a2f0-546e-8722-bcd11ce432ce
-- title:
--   Tensor-network algebra, six-site substitution, and rotor engine for Proposition 7.4
-- statement:
--   **Tensor-Network Algebra and Contraction Engine for Proposition 7.4 (Halving Pass):**
--
--   Over a field $k$ satisfying unique midpoints (`hUniqueMid`) and wide routing (`hWide`), we establish the five algebraic tensor-network building blocks used across subrounds, resets, and multi-beat passes in Proposition 7.4:
--
--   1. **Base change, $u$-powering, and primitive auxiliary tables:** Base-changing any trivalent $k$-network along a field homomorphism $\iota : k \to K$ commutes with evaluation; every table $T : \{0, 1\}^d \to k$ ($d \le 3$) satisfies $\operatorname{vol}_k(T^{\otimes u}) \le (d + 1) u$; and the $u$-powered primitive tables $\mathrm{const}_0, \mathrm{const}_1, \mathrm{idWire}, \mathrm{copy}_3$ have $\operatorname{vol}_k \le 2u, 2u, 3u, 4u$, respectively.
--   2. **Base-changed six-site gadget and parallel multi-pair substitution:** Extracting $(b_{\mathrm{gad}}, \lambda, |\Gamma_{\mathrm{gad}}|, \mathrm{bundles}, C_{\mathrm{loc}})$ from `six_sites_gadget`, for every $z \ge 1$ the gadget tables $\mathrm{gadTab}_{\gamma, v}$ have arity $\le 10 b_{\mathrm{gad}} z$, trivalent volume $\le C_{\mathrm{loc}} z^2$, and exact base-changed identity
--      \[
--        \sum_{\gamma \in \Gamma_{\mathrm{gad}}} \sum_{\text{wires}} \prod_{v \in S_6} \iota\bigl(\mathrm{gadTab}_{\gamma, v}(\cdots)\bigr) \;=\; \mathbf{1}[x_A = x_B \wedge x_C = x_D]
--      \]
--      over every extension $K / k$; simultaneously substituting $P$ pairwise-disjoint edge pairs of width $b_{\mathrm{gad}} z$ inside any finite $K$-multigraph preserves network evaluation.
--   3. **Wide-routing rotor extraction and $u$-powered permutation routing:** For every $\zeta > 0$, there exist $a \ge 2$ and $C > 0$ such that for all $y \ge 1$ and $w_0 \ge y^a$, $\mathrm{Tag}(y, w_0)$ is computed by a trivalent $k$-network $\mathcal{R}$ of size $\le C \cdot 2^y w_0 y^\zeta$; pinning the tag ports of $\mathcal{R}^{\otimes u}$ to any bijection $\pi \in S_{2^y}$ evaluates over any $K / k$ to $\mathbf{1}[\forall a, \mathrm{out}_{\pi(a)} = \mathrm{in}_a]$.
--   4. **Finite-multigraph partition contraction:** Contracting any finite $K$-multigraph along a vertex partition $\mathrm{dest} : V \to C$ preserves network evaluation identically.
--   5. **Parallel edge splitting:** Splitting edges of width $\sum_j w_{e, j}$ into parallel sub-edges of widths $w_{e, j}$ preserves finite $K$-multigraph evaluation identically.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Tensor-network algebra & contraction engine for Proposition 7.4 (Halving pass):**
1. **Base-change & `u`-powering of trivalent `TensorNet`s:**
   - Base-changing any `N : TensorNet k nExt` along `ι : k →+* K` commutes with `eval` and gives
     `netVol K (ι ∘ U) ≤ netVol k U`.
   - For any `d ≤ 3`, `T : (Fin d → Bool) → k`, and `u ≥ 1`, `tensorPowFun u T` has
     `netVol k ≤ (d + 1) * u`.
   - Explicit `u`-powered `const0`, `const1`, `idWire`, and `copy3` auxiliary `k`-tables with
     `netVol k ≤ 4 * u`.
2. **Base-changed `six_sites_gadget` + parallel multi-pair substitution on finite multigraphs:**
   - Extracts `(b_gad, lam, numGad, bundles, C_loc, gadTab)` from `hUniqueMid` with `b_star := 2 * b_gad`
     and `siteArity z γ v ≤ 5 * b_star * z`.
   - Splitting any edge of width `∑ i, w_i` into parallel sub-edges preserves multigraph evaluation.
   - Simultaneously substituting `P` pairwise-distinct edge pairs `(e₁ t, e₂ t)` of width `b_gad * z`
     by `∑ γ : Fin P → Fin numGad` of `P` copies of `gadTab` preserves multigraph evaluation over any `K`.
3. **Wide-routing `tagFun` rotor extraction & `u`-powered permutation routing:**
   - From `hWide`, for every `ζ > 0` there exist `a ≥ 2`, `C > 0` such that for `y ≥ 1`, `w₀ ≥ y^a`,
     there is a trivalent `ℛ : TensorNet k (2^y * (y + 2 * w₀))` computing `tagFun k y w₀` with
     `ℛ.size ≤ C * 2^y * w₀ * y^ζ`.
   - Attaching `const0^{⊗ u}` / `const1^{⊗ u}` to the `2^y * y` tag ports of `ℛ^{⊗ u}` computes
     `∏ a, δ(out_{π a} = in_a)` over any `K` (`ι : k →+* K`) for every bijection `π` on `Fin (2^y)`.
4. **Generic graph partition contraction:**
   - Contracting a finite multigraph network along any `dest : Fin V → Fin C` preserves evaluation
     over any `K`.
5. **Two-stage cell-contraction composition:**
   - Flattening two consecutive cell contractions preserves exact table contraction, member partition,
     attachment bounds/soundness/uniqueness, and internal/outer bundle fanout `≤ 2`. -/
theorem halving_tensor_engine
    (k : Type) [Field k]
    (hUniqueMid : ∀ (K : Type) [Field K] {d : ℕ} (hd : 1 < d) (P : Price K d hd)
      (a b z z' : Fin d),
      0 < P.dist a b →
      P.dist a z = (1 / 2) * P.dist a b →
      P.dist z b = (1 / 2) * P.dist a b →
      P.dist a z' = (1 / 2) * P.dist a b →
      P.dist z' b = (1 / 2) * P.dist a b →
      P.dist z z' = 0)
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    -- (1) Base-change, `u`-powering, and primitive `u`-powered aux tables
    ((∀ (K : Type) [Field K] (ι : k →+* K) (nExt : ℕ) (N : TensorNet k nExt)
        (x : Fin nExt → Bool),
        ι (N.eval x) =
          ({ numVerts := N.numVerts
             numIntEdges := N.numIntEdges
             deg := N.deg
             wire := N.wire
             int_deg_le_two := N.int_deg_le_two
             ext_deg_le_one := N.ext_deg_le_one
             table := fun v a => ι (N.table v a) } : TensorNet K nExt).eval x) ∧
     (∀ (d u : ℕ) (T : (Fin d → Bool) → k), d ≤ 3 → 1 ≤ u →
        netVol k (tensorPowFun u T) ≤ (d + 1) * u) ∧
     (∀ u : ℕ, 1 ≤ u →
        let const0Tab : (Fin u → Bool) → k := fun x =>
          if ∀ i : Fin u, x i = false then 1 else 0
        let const1Tab : (Fin u → Bool) → k := fun x =>
          if ∀ i : Fin u, x i = true then 1 else 0
        let idWireTab : (Fin (2 * u) → Bool) → k := fun x =>
          if ∀ i : Fin u,
            x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_two))⟩ =
            x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
          then 1 else 0
        let copy3Tab : (Fin (3 * u) → Bool) → k := fun x =>
          if ∀ i : Fin u,
            x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_succ 2))⟩ =
              x ⟨u + i.1, Nat.lt_of_lt_of_le
                (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
                (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ ∧
            x ⟨u + i.1, Nat.lt_of_lt_of_le
                (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm)
                (Nat.mul_le_mul_right u (Nat.le_succ 2))⟩ =
              x ⟨2 * u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 (2 * u))
                (Nat.succ_mul 2 u).symm⟩
          then 1 else 0
        netVol k const0Tab ≤ 2 * u ∧
        netVol k const1Tab ≤ 2 * u ∧
        netVol k idWireTab ≤ 3 * u ∧
        netVol k copy3Tab ≤ 4 * u)) ∧
    -- (2) Base-changed `six_sites_gadget` + parallel edge splitting + multi-pair substitution
    (∃ (b_gad : ℕ) (lam : ℝ) (numGad : ℕ)
       (bundles : Fin numGad → Fin 8 → ℕ) (C_loc : ℕ),
      1 ≤ b_gad ∧ 0 < lam ∧ lam < 2 ∧ 1 ≤ numGad ∧
      (∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ)) ∧
      (∀ γ : Fin numGad,
        (∑ i : Fin 4, (bundles γ (Fin.castAdd 4 i) : ℝ)) ≤ lam * (b_gad : ℝ) ∨
        (∑ i : Fin 4, (bundles γ (Fin.natAdd 4 i) : ℝ)) ≤ lam * (b_gad : ℝ)) ∧
      ∀ (z : ℕ), 1 ≤ z →
        let E_perm : Fin 8 → Fin 6 × Fin 6 :=
          ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
        let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_gad * z else 0
        let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
          if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
        let siteArity (γ : Fin numGad) (v : Fin 6) : ℕ :=
          extBits v +
            (edgeLen γ v 0 + (edgeLen γ v 1 + (edgeLen γ v 2 + (edgeLen γ v 3 +
              (edgeLen γ v 4 + (edgeLen γ v 5 + (edgeLen γ v 6 + edgeLen γ v 7)))))))
        (∀ γ v, siteArity γ v ≤ 5 * (2 * b_gad) * z) ∧
        ∃ (gadTab : (γ : Fin numGad) → (v : Fin 6) →
            (Fin (siteArity γ v) → Bool) → k),
          (∀ γ v, netVol k (gadTab γ v) ≤ C_loc * z ^ 2) ∧
          -- Base-changed single gadget identity
          (∀ (K : Type) [Field K] (ι : k →+* K)
            (xA xB xC xD : Fin (b_gad * z) → Bool),
            (∑ γ : Fin numGad,
              ∑ wireBits : (e : Fin 8) → Fin (bundles γ e * z) → Bool,
                ∏ v : Fin 6,
                  let extVec : Fin (extBits v) → Bool := fun j =>
                    if h0 : v.1 = 0 then xA (j.cast (if_pos (h0.symm ▸ Nat.zero_lt_succ 3)))
                    else if h1 : v.1 = 1 then xB (j.cast (if_pos (h1.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
                    else if h2 : v.1 = 2 then xC (j.cast (if_pos (h2.symm ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))))
                    else if h3 : v.1 = 3 then xD (j.cast (if_pos (h3.symm ▸ Nat.lt_succ_self 3)))
                    else false
                  let slice (e : Fin 8) : Fin (edgeLen γ v e) → Bool :=
                    if h : (E_perm e).1 = v ∨ (E_perm e).2 = v then
                      fun j => wireBits e (j.cast (if_pos h))
                    else fun _ => false
                  ι (gadTab γ v
                    (Fin.append extVec
                      (Fin.append (slice 0)
                        (Fin.append (slice 1)
                          (Fin.append (slice 2)
                            (Fin.append (slice 3)
                              (Fin.append (slice 4)
                                (Fin.append (slice 5)
                                  (Fin.append (slice 6)
                                    (slice 7))))))))))) =
              if xA = xB ∧ xC = xD then (1 : K) else 0) ∧
          -- Parallel substitution of `P` disjoint edge pairs in any finite multigraph over `K`
          (∀ (K : Type) [Field K] (ι : k →+* K)
            (V E P : ℕ) (uE vE : Fin E → Fin V) (wE : Fin E → ℕ)
            (tab : ∀ v : Fin V,
              ((e : Fin E) → uE e = v → Fin (wE e) → Bool) →
              ((e : Fin E) → vE e = v → Fin (wE e) → Bool) → K)
            (pairE₁ pairE₂ : Fin P → Fin E)
            (hwP : ∀ t, wE (pairE₁ t) = b_gad * z ∧ wE (pairE₂ t) = b_gad * z),
            (∀ t, pairE₁ t ≠ pairE₂ t) →
            (∀ t₁ t₂, t₁ ≠ t₂ →
              pairE₁ t₁ ≠ pairE₁ t₂ ∧ pairE₁ t₁ ≠ pairE₂ t₂ ∧
              pairE₂ t₁ ≠ pairE₁ t₂ ∧ pairE₂ t₁ ≠ pairE₂ t₂) →
            let isPaired (e : Fin E) : Prop := ∃ t : Fin P, e = pairE₁ t ∨ e = pairE₂ t
            (∑ assign : (e : Fin E) → Fin (wE e) → Bool,
              ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
            ∑ γ : Fin P → Fin numGad,
              ∑ restA : (e : { e : Fin E // ¬isPaired e }) → Fin (wE e.1) → Bool,
                ∑ extA : Fin P → Fin 4 → Fin (b_gad * z) → Bool,
                  ∑ intA : (t : Fin P) → (j : Fin 8) → Fin (bundles (γ t) j * z) → Bool,
                    (∏ v : Fin V,
                      let readSrc (e : Fin E) (_ : uE e = v) (b : Fin (wE e)) : Bool :=
                        if h1 : ∃ t, e = pairE₁ t then
                          extA h1.choose 0 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                        else if h2 : ∃ t, e = pairE₂ t then
                          extA h2.choose 2 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
                      let readDst (e : Fin E) (_ : vE e = v) (b : Fin (wE e)) : Bool :=
                        if h1 : ∃ t, e = pairE₁ t then
                          extA h1.choose 1 (b.cast ((congrArg wE h1.choose_spec).trans (hwP h1.choose).1))
                        else if h2 : ∃ t, e = pairE₂ t then
                          extA h2.choose 3 (b.cast ((congrArg wE h2.choose_spec).trans (hwP h2.choose).2))
                        else restA ⟨e, fun ⟨t, ht⟩ => ht.elim (fun he => h1 ⟨t, he⟩) (fun he => h2 ⟨t, he⟩)⟩ b
                      tab v readSrc readDst) *
                    (∏ t : Fin P, ∏ s : Fin 6,
                      let extVec : Fin (extBits s) → Bool := fun j =>
                        if hs : s.1 < 4 then extA t ⟨s.1, hs⟩ (j.cast (if_pos hs)) else false
                      let slice (e8 : Fin 8) : Fin (edgeLen (γ t) s e8) → Bool :=
                        if h : (E_perm e8).1 = s ∨ (E_perm e8).2 = s then
                          fun j => intA t e8 (j.cast (if_pos h))
                        else fun _ => false
                      ι (gadTab (γ t) s
                        (Fin.append extVec
                          (Fin.append (slice 0)
                            (Fin.append (slice 1)
                              (Fin.append (slice 2)
                                (Fin.append (slice 3)
                                  (Fin.append (slice 4)
                                    (Fin.append (slice 5)
                                      (Fin.append (slice 6)
                                        (slice 7))))))))))))) ∧
    -- (3) Wide-routing `tagFun` rotor extraction & `u`-powered permutation identity
    (∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ y w₀ : ℕ, 1 ≤ y → y ^ a ≤ w₀ →
          ∃ ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)),
            ℛ.isTrivalent ∧
            ℛ.eval = tagFun k y w₀ ∧
            (ℛ.size : ℝ) ≤ C * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
            ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
              (π : Equiv.Perm (Fin (2 ^ y)))
              (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
              (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
                ∏ v : Fin ℛ.numVerts,
                  ι (tensorPowFun u (ℛ.table v) fun p =>
                    let pr := finProdFinEquiv.symm p
                    match ℛ.wire v pr.2 with
                    | Sum.inl ie => intA ie pr.1
                    | Sum.inr extBit =>
                        let ep := finProdFinEquiv.symm extBit
                        let aIdx : Fin (2 ^ y) := ep.1
                        if h1 : ep.2.1 < y then Nat.testBit (π aIdx).1 ep.2.1
                        else if h2 : ep.2.1 < y + w₀ then
                          inPay aIdx ⟨ep.2.1 - y, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ pr.1
                        else
                          outPay aIdx ⟨ep.2.1 - (y + w₀),
                            Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2)
                              (Nat.lt_of_lt_of_eq ep.2.2
                                ((congrArg (y + ·) (Nat.two_mul w₀)).trans
                                  (Nat.add_assoc y w₀ w₀).symm))⟩ pr.1)) =
                if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
                    outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0) ∧
    -- (4) Generic finite-multigraph partition contraction
    (∀ (K : Type) [Field K] (V E C : ℕ)
      (uE vE : Fin E → Fin V) (wE : Fin E → ℕ)
      (tab : ∀ v : Fin V,
        ((e : Fin E) → uE e = v → Fin (wE e) → Bool) →
        ((e : Fin E) → vE e = v → Fin (wE e) → Bool) → K)
      (dest : Fin V → Fin C),
      (∑ assign : (e : Fin E) → Fin (wE e) → Bool,
        ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
      ∑ outerA : (e : { e : Fin E // dest (uE e) ≠ dest (vE e) }) → Fin (wE e.1) → Bool,
        ∏ c : Fin C,
          ∑ intA : (e : { e : Fin E // dest (uE e) = c ∧ dest (vE e) = c }) → Fin (wE e.1) → Bool,
            ∏ v : { v : Fin V // dest v = c },
              let readSrc (e : Fin E) (he : uE e = v.1) (b : Fin (wE e)) : Bool :=
                if h : dest (uE e) = dest (vE e) then
                  intA ⟨e, ⟨(congrArg dest he).trans v.2, h.symm.trans ((congrArg dest he).trans v.2)⟩⟩ b
                else outerA ⟨e, h⟩ b
              let readDst (e : Fin E) (he : vE e = v.1) (b : Fin (wE e)) : Bool :=
                if h : dest (uE e) = dest (vE e) then
                  intA ⟨e, ⟨h.trans ((congrArg dest he).trans v.2), (congrArg dest he).trans v.2⟩⟩ b
                else outerA ⟨e, h⟩ b
              tab v.1 readSrc readDst) ∧
    -- (5) Parallel edge splitting on a finite multigraph
    (∀ (K : Type) [Field K] (V E : ℕ)
      (uE vE : Fin E → Fin V) (kSplit : Fin E → ℕ)
      (subW : (e : Fin E) → Fin (kSplit e) → ℕ)
      (tab : ∀ v : Fin V,
        ((e : Fin E) → uE e = v → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) →
        ((e : Fin E) → vE e = v → Fin (∑ j : Fin (kSplit e), subW e j) → Bool) → K)
      (splitEquiv : ∀ e : Fin E,
        Fin (∑ j : Fin (kSplit e), subW e j) ≃ Σ j : Fin (kSplit e), Fin (subW e j)),
      (∑ assign : (e : Fin E) → Fin (∑ j : Fin (kSplit e), subW e j) → Bool,
        ∏ v : Fin V, tab v (fun e _ b => assign e b) (fun e _ b => assign e b)) =
      ∑ assign' : (e : Fin E) → (j : Fin (kSplit e)) → Fin (subW e j) → Bool,
        ∏ v : Fin V,
          tab v
            (fun e _ b => assign' e (splitEquiv e b).1 (splitEquiv e b).2)
            (fun e _ b => assign' e (splitEquiv e b).1 (splitEquiv e b).2)) := by
  sorry

end SimpleOmega94
