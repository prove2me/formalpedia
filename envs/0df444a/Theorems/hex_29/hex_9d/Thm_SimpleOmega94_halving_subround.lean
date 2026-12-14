-- Prove2me | Theorems.hex_29.hex_9d.Thm_SimpleOmega94_halving_subround
-- name    : SimpleOmega94.halving_subround
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T22:12:27.794734+00:00
-- url     : https://prove2.me/theorems/299df541-a659-59f4-b6a5-4bbe84eadbfa
-- title:
--   Halving Pass Step 1: Computable Wire-Halving Subround
-- statement:
--   This theorem formalizes Step 1 of Proposition 7.4 (`SimpleOmega94.halving_pass`): a complete, purely computable wire-halving subround over an arbitrary field extension $K / k$ using the six-sites gadget from `halving_tensor_engine`.
--
--   Given a six-sites gadget $(b_{\mathrm{gad}}, \lambda, \mathrm{numGad}, \mathrm{bundles}, \mathrm{gadTab})$ over $k$ with $b_{\mathrm{gad}} \ge 1$, $0 < \lambda < 2$, $\sum_{e=0}^7 \mathrm{bundles}(\gamma, e) \le 2\lambda b_{\mathrm{gad}}$, and exact 6-vertex evaluation identity
--   $$
--   \sum_{\gamma \in \mathrm{Fin}\,\mathrm{numGad}} \sum_{\mathrm{wireBits}} \prod_{v \in \mathrm{Fin}\,6} \iota\bigl(\mathrm{gadTab}(z, \gamma, v)(\dots)\bigr) \;=\; \mathbf{1}[x_A = x_B \wedge x_C = x_D],
--   $$
--   set $b_* := 2 b_{\mathrm{gad}}$ and contraction rate $\rho_{\mathrm{sub}} := 1 - (2 - \lambda)/32 < 1$. For every active-degree bound $\Delta \ge 1$, open masked network $(H, E, \mu, \mathrm{isFrozen}, \mathrm{src}, \mathrm{dst}, \mathrm{shift}, \mathrm{width}, \mathrm{loadNat})$ on $2^\mu$ blocks with unit $u = b_* z$ ($b_* \mid u$), scale $S_{\mathrm{scale}} \ge 1$, dyadic group size $r = 2^\varrho \ge c_{\mathrm{sub}}$ ($\varrho \le \mu$, $\mu_{\mathrm{out}} = \mu - \varrho$), error floor $\sigma \ge c_{\mathrm{sub}} H 2^\mu B / r$, and explicit mixing/colony-depth maps $(\alpha\mathrm{Perm}, \mathrm{colColor}, \mathrm{colDepth})$ (supplied by `halving_mixing` and `halving_colonies_and_bases`), the theorem exposes the explicit computable subround construction over subround parameters $\mathrm{SubParam} := \mathrm{Fin}(r - 1) \times (\mathrm{Fin}\,\varrho \to \mathrm{Bool}) \times \mathrm{Bool}$ and proves:
--
--   1. **Uniform structural bounds (for every subround parameter `sub` and every gadget branch $b$):** The output masked network on $3 r H$ positions and $2^{\mu_{\mathrm{out}}}$ blocks has no frozen–frozen edges, active degree $\le c_{\mathrm{deg}}$, full degree $\le D_{\mathrm{full,out}}$ with $\lfloor \log_2(2 D_{\mathrm{full,out}}) \rfloor \le c_{\nabla,\mathrm{sub}} \lfloor \log_2(2 D_{\mathrm{full}}) \rfloor$, active widths divisible by $z = u / b_*$, host-graph locality $\le 3$, member-to-cell locality $\le 1$, frozen load $\le A S_{\mathrm{scale}} B$ with contiguous tether slices, merged active cell load $\le 2 A S_{\mathrm{scale}} B$, per-cell auxiliary/bundle/attachment counts bounded by $c_{B,\mathrm{sub}}$, global auxiliary arity $\le 6 X$, and atomic bundle fanout $\le 2$.
--   2. **Exact value preservation:** Over **any** field extension $\iota : k \to+* K$ and for **every** subround parameter `sub`, external degree profile `extDeg`, vertex tables `table`, and external assignment `ext`, the original network value equals the exact sum over all gadget branches $b \in \mathrm{Fin}(\mathrm{numGad}^{\mathrm{numPairs}(\mathrm{sub})})$ of the output subround network values.
--   3. **Worst-branch expected wire-width contraction:** In terms of the pure natural-number objective $\mathrm{savedHalf}(\mathrm{sub})$, every branch $b$ obeys
--      $$
--      X_{\mathrm{out}}(\mathrm{sub}, b) \;\le\; X - \frac{2 - \lambda}{2}\,\mathrm{savedHalf}(\mathrm{sub}),
--      $$
--      and averaging uniformly over $\mathrm{sub} \in \mathrm{SubParam}$ satisfies
--      $$
--      \frac{1}{|\mathrm{SubParam}|} \sum_{\mathrm{sub}} \left(X - \frac{2 - \lambda}{2}\,\mathrm{savedHalf}(\mathrm{sub})\right) \;\le\; \rho_{\mathrm{sub}} X + 2 T + Z_q + \sigma + 2 E_{\mathrm{extra}}.
--      $$
--
--   Iterating `halving_subround` for $T_{\mathrm{sub}}$ subrounds followed by one `halving_reset` step yields the full parameterized beat and word-RAM halving pass of Proposition 7.4 (`SimpleOmega94.halving_pass`) and feeds directly into the batched compression rounds of Proposition 7.6 (`SimpleOmega94.network_compression`).

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step 1 of Proposition 7.4 (Pure computable wire-halving subround over any `K / k`):**
Given a six-sites gadget `(b_gad, lam, numGad, bundles, C_loc, gadTab)` over `k` (extracted once
from `halving_tensor_engine` Clause (2), with `b_star := 2 * b_gad`), an initial active degree
bound `Δ ≥ 1`, an open masked network `(H, E, μ, isFrozen, src, dst, shift, width, loadNat)`
with unit `u = b_star * z` (`b_star ∣ u`), scale `S_scale ≥ 1`, incident edge tables
`actInc : Fin H → Fin Δ → Option (Fin E × Bool)` and
`tethInc : Fin H → Fin D_full → Option (Fin E × Bool)`, and explicit mixing & colony-depth maps
`(αPerm, colColor, colDepth)` satisfying the hypotheses proved by `halving_mixing` and
`halving_colonies_and_bases`:

Exposes the **exact pure computable combinatorial subround construction** (`colSlot`,
`applyRelCode`, `relCodeOf`, `thinPref`, `packIdx`, `ttHalfCount`, `greedyAssign`, `savedHalf`,
`pairList`, `takeCol`, `cellOfIn`, `frozenPos_out`, `siteDest`, static host graph
`(3 * r * H, E_out, src_out, dst_out, shift_out)`, atomic wires `atomList`, and concatenated
`width_out`), and proves:
1. **Uniform structural bounds** for EVERY `sub` and EVERY branch `b : Fin (numGad ^ numPairs sub)`:
   no frozen--frozen edges, active degree `≤ c_deg`, full degree `≤ D_full_out` with
   `Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full)`, active widths divisible by
   `z = u / b_star`, host-graph locality `≤ 3`, member-to-cell locality `≤ 1`, frozen load `≤ A * S_scale * B`
   and contiguous tether slices, active cell merged `loadNat ≤ 2 * A * S_scale * B`, active output
   width / aux arity / aux count / internal bundle count / attachment bounds `≤ c_B_sub * ...`,
   global aux arity `≤ 6 * X`, and atomic bundle fanout `≤ 2`.
2. **Exact value preservation** over ANY extension field `K` (`ι : k →+* K`) for EVERY `sub`,
   `extDeg`, `table`, and `ext`, via `split_edges_eval`, `parallel_six_sites_subst`, and
   `contract_partition`.
3. **Worst-branch expected wire-width contraction** via the pure-`ℕ` integer objective `savedHalf sub`:
   - `∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), (X_out sub b : ℝ) ≤ (X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ)`, and
   - `(∑ sub, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) / |SubParam| ≤ ρ_sub * X + 2 * T + Z_q + σ + 2 * E_extra`,
   where `ρ_sub := 1 - (2 - lam) / 32 < 1`. -/
theorem halving_subround
    (k : Type) [Field k]
    (b_gad numGad : ℕ) (lam : ℝ) (bundles : Fin numGad → Fin 8 → ℕ)
    (hb_gad : 1 ≤ b_gad) (hlam_pos : 0 < lam) (hlam_lt : lam < 2) (hnumGad : 1 ≤ numGad)
    (hbundles_sum : ∀ γ : Fin numGad, (∑ e : Fin 8, (bundles γ e : ℝ)) ≤ 2 * lam * (b_gad : ℝ))
    (gadTab : ∀ (z : ℕ), 1 ≤ z → (γ : Fin numGad) → (v : Fin 6) →
      let E_perm : Fin 8 → Fin 6 × Fin 6 :=
        ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
      let extBits : ℕ := if v.1 < 4 then b_gad * z else 0
      let edgeLen (e : Fin 8) : ℕ :=
        if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
      (Fin (extBits + (edgeLen 0 + (edgeLen 1 + (edgeLen 2 + (edgeLen 3 +
        (edgeLen 4 + (edgeLen 5 + (edgeLen 6 + edgeLen 7)))))))) → Bool) → k)
    (hgad_id : ∀ (K : Type) [Field K] (ι : k →+* K) (z : ℕ) (hz : 1 ≤ z)
      (xA xB xC xD : Fin (b_gad * z) → Bool),
      let E_perm : Fin 8 → Fin 6 × Fin 6 :=
        ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
      let extBits (v : Fin 6) : ℕ := if v.1 < 4 then b_gad * z else 0
      let edgeLen (γ : Fin numGad) (v : Fin 6) (e : Fin 8) : ℕ :=
        if (E_perm e).1 = v ∨ (E_perm e).2 = v then bundles γ e * z else 0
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
            ι (gadTab z hz γ v
              (Fin.append extVec
                (Fin.append (slice 0) (Fin.append (slice 1) (Fin.append (slice 2)
                  (Fin.append (slice 3) (Fin.append (slice 4) (Fin.append (slice 5)
                    (Fin.append (slice 6) (slice 7))))))))))) =
        if xA = xB ∧ xC = xD then (1 : K) else 0) :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let E_perm : Fin 8 → Fin 6 × Fin 6 :=
      ![(5, 3), (2, 4), (2, 1), (4, 1), (0, 5), (0, 2), (5, 2), (3, 4)]
    let siteArity (z : ℕ) (γ : Fin numGad) (v : Fin 6) : ℕ :=
      (if v.1 < 4 then b_gad * z else 0) +
        ((if (E_perm 0).1 = v ∨ (E_perm 0).2 = v then bundles γ 0 * z else 0) +
         ((if (E_perm 1).1 = v ∨ (E_perm 1).2 = v then bundles γ 1 * z else 0) +
          ((if (E_perm 2).1 = v ∨ (E_perm 2).2 = v then bundles γ 2 * z else 0) +
           ((if (E_perm 3).1 = v ∨ (E_perm 3).2 = v then bundles γ 3 * z else 0) +
            ((if (E_perm 4).1 = v ∨ (E_perm 4).2 = v then bundles γ 4 * z else 0) +
             ((if (E_perm 5).1 = v ∨ (E_perm 5).2 = v then bundles γ 5 * z else 0) +
              ((if (E_perm 6).1 = v ∨ (E_perm 6).2 = v then bundles γ 6 * z else 0) +
               (if (E_perm 7).1 = v ∨ (E_perm 7).2 = v then bundles γ 7 * z else 0))))))))
    let b_star : ℕ := 2 * b_gad
    let ρ_sub : ℝ := 1 - (2 - lam) / 32
    let edgeStep (Δ D_full : ℕ) (isTeth : Bool) : ℕ :=
      if isTeth then 64 * Nat.clog 2 (2 * D_full) else 64 * Nat.clog 2 (2 * Δ)
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let colSlot (j p : ℕ) : ℕ := 2 ^ j - 1 + p
    let depthOfSlot (sl : ℕ) : ℕ := Nat.log 2 (sl + 1)
    let prefixOfSlot (sl : ℕ) : ℕ := sl + 1 - 2 ^ Nat.log 2 (sl + 1)
    let applyRelCode (ϱ sMax j₁ p₁ τ_lo rc : ℕ) : Option (ℕ × ℕ) :=
      if rc ≤ sMax then
        if rc ≤ j₁ then
          some (j₁ - rc, (p₁ ^^^ (τ_lo >>> (ϱ - j₁))) >>> rc)
        else none
      else
        let m := rc - (sMax + 1) + 2
        let d := Nat.log 2 m
        let q := m - 2 ^ d
        if 1 ≤ d ∧ d ≤ sMax ∧ j₁ + d ≤ ϱ then
          let j₂ := j₁ + d
          some (j₂, ((p₁ <<< d) ^^^ q) ^^^ (τ_lo >>> (ϱ - j₂)))
        else none
    let relCodeOf (ϱ sMax j₁ j₂ p₂ τ_lo : ℕ) : ℕ :=
      if j₂ ≤ j₁ then j₁ - j₂
      else
        let d := j₂ - j₁
        let q := (p₂ ^^^ (τ_lo >>> (ϱ - j₂))) % 2 ^ d
        (sMax + 1) + (2 ^ d + q - 2)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let affineColor (ϱ φ : ℕ) (b₀ : Bool) (i : ℕ) : Bool :=
      xor (bitParity ϱ (φ &&& i)) b₀
    ∀ Δ : ℕ, 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * K_rc s_c
      let A : ℕ := 2 ^ Nat.clog 2 (1024 * (1 + K_1))
      let c_sub : ℕ := 2 * K_1 + 1
      let c_B_sub : ℕ := 100 * A
      let c_deg : ℕ := 2 * (Δ + 1) ^ 3 * (K_rc s_c) ^ 3
      let c_nabla_sub : ℕ := 512 * (s_c + 10)
      ∀ (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ),
        1 ≤ ϱ → ∀ (hϱμ : ϱ ≤ μ), Δ ≤ D_full → ∀ (hu_pos : 1 ≤ u), u ≤ B → ∀ (hb_dvd : b_star ∣ u),
        1 ≤ S_scale → c_sub ≤ 2 ^ ϱ →
        ((c_sub * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
        ∀ (isFrozen : Fin H → Bool)
          (src dst : Fin E → Fin H)
          (shift : Fin E → (Fin μ → Bool))
          (width : Fin E → (Fin μ → Bool) → ℕ)
          (loadNat : Fin H → (Fin μ → Bool) → ℕ)
          (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
          (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
          let r : ℕ := 2 ^ ϱ
          let μ_out : ℕ := μ - ϱ
          let z : ℕ := u / b_star
          let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
          let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
          let highBits (x : Fin μ → Bool) : Fin μ_out → Bool :=
            fun j => x ⟨j.1 + ϱ, Nat.add_lt_of_lt_sub j.2⟩
          let lowBits (x : Fin μ → Bool) : Fin ϱ → Bool :=
            fun j => x ⟨j.1, Nat.lt_of_lt_of_le j.2 hϱμ⟩
          let joinVec (g : Fin μ_out → Bool) (i : Fin ϱ → Bool) : Fin μ → Bool :=
            fun j => if h : j.1 < ϱ then i ⟨j.1, h⟩ else g ⟨j.1 - ϱ, Nat.sub_lt_sub_right (Nat.le_of_not_lt h) j.2⟩
          let xOf (g : Fin (2 ^ μ_out)) (i : Fin r) : Fin μ → Bool :=
            joinVec (natToBits g.1) (natToBits i.1)
          let shiftHi (e : Fin E) : Fin (2 ^ μ_out) :=
            ⟨bitsToNat (highBits (shift e)), bitsToNat_lt _⟩
          let shiftLo (e : Fin E) : Fin r :=
            ⟨bitsToNat (lowBits (shift e)), bitsToNat_lt _⟩
          let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
          let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
          let X : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true),
              ∑ x : Fin μ → Bool, width e x
          let T : ℕ :=
            ∑ e ∈ Finset.univ.filter (fun e => isTether e = true),
              ∑ x : Fin μ → Bool, width e x
          let Z_q : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = true),
              ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
          let E_extra : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v => isFrozen v = false),
              ∑ x : Fin μ → Bool,
                ((loadNat v x - S_scale * (outWidth v x + inWidth v x) : ℕ) : ℝ)) /
              (S_scale : ℝ)
          let graphDistLe (d : ℕ) (u₀ v₀ : Fin H) : Prop :=
            ∃ (len : ℕ) (walk : Fin (len + 1) → Fin H),
              len ≤ d ∧ walk 0 = u₀ ∧ walk (Fin.last len) = v₀ ∧
              ∀ j : Fin len, ∃ e : Fin E,
                (src e = walk j.castSucc ∧ dst e = walk j.succ) ∨
                (dst e = walk j.castSucc ∧ src e = walk j.succ)
          -- Masked network & incidence-table hypotheses:
          (∀ e : Fin E, ¬(isFrozen (src e) = true ∧ isFrozen (dst e) = true)) →
          (∀ v : Fin H, isFrozen v = false →
            ∀ (e : Fin E) (isDst : Bool),
              (isActEdge e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin Δ, actInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, actInc v idx₁ = some p → actInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ v : Fin H,
            ∀ (e : Fin E) (isDst : Bool),
              (isTether e = true ∧ (if isDst then dst e = v else src e = v)) ↔
                ∃ idx : Fin D_full, tethInc v idx = some (e, isDst)) →
          (∀ v idx₁ idx₂ p, tethInc v idx₁ = some p → tethInc v idx₂ = some p → idx₁ = idx₂) →
          (∀ e x, isActEdge e = true → u ∣ width e x) →
          (∀ v x, loadNat v x ≤ S_scale * B) →
          (∀ v x, isFrozen v = false →
            S_scale * (outWidth v x + inWidth v x) ≤ loadNat v x) →
          -- Explicit mixing family `αPerm` and colony depth `colDepth` (from `halving_mixing` & `halving_colonies_and_bases`)
          ∀ (αPerm : Fin (r - 1) → Equiv.Perm (Fin r))
            (colDepth : Fin (r - 1) → Fin H → Fin (2 ^ μ_out) → Fin r → ℕ),
            (∀ α (i₁ i₂ : Fin r),
              (αPerm α ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 =
                (αPerm α i₁).1 ^^^ (αPerm α i₂).1) →
            (∀ α v g i,
              let j := colDepth α v g i
              j ≤ ϱ ∧
              (∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  (αPerm α i').1 >>> (ϱ - j) = (αPerm α i).1 >>> (ϱ - j)),
                loadNat v (xOf g i')) ≤ A * S_scale * B) →
            (∀ α e g i,
              let g' : Fin (2 ^ μ_out) := ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
              let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
              let j₁ := colDepth α (src e) g i
              let j₂ := colDepth α (dst e) g' i'
              j₁ ≤ j₂ + edgeStep Δ D_full (isTether e) ∧
              j₂ ≤ j₁ + edgeStep Δ D_full (isTether e)) →
            (let colCount (α : Fin (r - 1)) : ℕ :=
               ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out),
                 (Finset.univ.image fun i : Fin r =>
                   let j := colDepth α v g i
                   (j, (αPerm α i).1 >>> (ϱ - j))).card
             (∑ α : Fin (r - 1), (colCount α : ℝ)) / ((r - 1 : ℕ) : ℝ) ≤
               ((H * 2 ^ μ_out : ℕ) : ℝ) +
               (12 / ((A * S_scale * B : ℕ) : ℝ)) *
                 ∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) →
            -- Pure computable subround definitions for every `sub = (α, φ, b₀)`
            let SubParam := Fin (r - 1) × (Fin ϱ → Bool) × Bool
            let FrozenOcc := { vx : Fin H × (Fin μ → Bool) // isFrozen vx.1 = true }
            let isZeroAct (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : Bool :=
              !isFrozen v && decide (outWidth v (xOf g i) + inWidth v (xOf g i) = 0)
            let colSlotOf (α : Fin (r - 1)) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let j := colDepth α v g i
              colSlot j ((αPerm α i).1 >>> (ϱ - j))
            let thinPref (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i' ∈ Finset.univ.filter (fun i' : Fin r =>
                  isZeroAct v g i' = false ∧
                  affineColor ϱ φ b₀ i'.1 = false ∧
                  colSlotOf α v g i' = colSlotOf α v g i ∧
                  (αPerm α i').1 < (αPerm α i).1),
                loadNat v (xOf g i')
            let packIdx (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              thinPref sub v g i / (S_scale * B)
            let packDem (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                loadNat v (xOf g i)
            let edgeWidthAt (e : Fin E) (isDst : Bool) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              if isDst then width e (xorVec (xOf g i) (shift e)) else width e (xOf g i)
            let actWidthAt (v : Fin H) (g : Fin (2 ^ μ_out)) (i : Fin r) : ℕ :=
              ∑ aIdx : Fin Δ,
                Option.elim (actInc v aIdx) 0 (fun p => edgeWidthAt p.1 p.2 g i)
            let packHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl m : ℕ) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                  isZeroAct v g i = false ∧
                  affineColor ϱ φ b₀ i.1 = false ∧
                  colSlotOf α v g i = sl ∧
                  packIdx sub v g i = m),
                (actWidthAt v g i / u)
            let slotTarget (α : Fin (r - 1)) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ)
                (rIdx : Fin K_1) : Option (Fin H × Fin (2 ^ μ_out) × ℕ) :=
              let aIdx : Fin Δ := ⟨rIdx.1 / K_rc s_c,
                Nat.div_lt_of_lt_mul (Nat.mul_comm Δ (K_rc s_c) ▸ rIdx.2)⟩
              let rc : ℕ := rIdx.1 % K_rc s_c
              Option.elim (actInc v aIdx) none fun p =>
                let e := p.1; let isDst := p.2
                let v' := if isDst then src e else dst e
                let g' : Fin (2 ^ μ_out) :=
                  ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                Option.elim
                  (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                    (αPerm α (shiftLo e)).1 rc)
                  none fun jp => some (v', g', colSlot jp.1 jp.2)
            let ttHalfCount (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ)
                (rIdx : Fin K_1) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              let aIdx : Fin Δ := ⟨rIdx.1 / K_rc s_c,
                Nat.div_lt_of_lt_mul (Nat.mul_comm Δ (K_rc s_c) ▸ rIdx.2)⟩
              let rc : ℕ := rIdx.1 % K_rc s_c
              Option.elim (actInc v aIdx) 0 fun p =>
                let e := p.1; let isDst := p.2
                if bitParity ϱ (φ &&& (shiftLo e).1) = true then 0
                else
                  let v' := if isDst then src e else dst e
                  let g' : Fin (2 ^ μ_out) :=
                    ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                  Option.elim
                    (applyRelCode ϱ s_c (depthOfSlot sl) (prefixOfSlot sl)
                      (αPerm α (shiftLo e)).1 rc)
                    0 fun jp =>
                      let sl' := colSlot jp.1 jp.2
                      if v' = v ∧ g' = g ∧ sl' = sl then 0
                      else
                        ∑ i ∈ Finset.univ.filter (fun i : Fin r =>
                            isZeroAct v g i = false ∧
                            affineColor ϱ φ b₀ i.1 = true ∧
                            colSlotOf α v g i = sl ∧
                            let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                            colSlotOf α v' g' i' = sl' ∧
                            relCodeOf ϱ s_c (colDepth α v g i) (colDepth α v' g' i')
                              ((αPerm α i').1 >>> (ϱ - colDepth α v' g' i'))
                              (αPerm α (shiftLo e)).1 = rc),
                          (edgeWidthAt e isDst g i / u)
            -- `remCap` greedy pairing of packs `0..A-1` to slots `Fin K_1`
            let greedyAssign (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) :
                Fin A → Option (Fin K_1 × ℕ) :=
              (Fin.foldl A
                (fun (st : (Fin K_1 → ℕ) × (Fin K_1 → ℕ) × (Fin A → Option (Fin K_1 × ℕ)) × Bool)
                    (m : Fin A) =>
                  let remCap := st.1
                  let usedH := st.2.1
                  let asgn := st.2.2.1
                  let stopped := st.2.2.2
                  let km := packHalfCount sub v g sl m.1
                  let dm := packDem sub v g sl m.1
                  if stopped || decide (km = 0) then st
                  else
                    Option.elim
                      ((List.finRange K_1).find? (fun rIdx => decide (dm ≤ remCap rIdx)))
                      (remCap, usedH, asgn, true)
                      fun rIdx =>
                        (fun r' => if r' = rIdx then remCap r' - dm else remCap r',
                         fun r' => if r' = rIdx then usedH r' + km else usedH r',
                         fun m' => if m' = m then some (rIdx, usedH rIdx) else asgn m',
                         false))
                (fun rIdx => S_scale * u * ttHalfCount sub v g sl rIdx,
                 fun _ => 0,
                 fun _ => none,
                 false)).2.2.1
            let numPairsCol (sub : SubParam) (v : Fin H) (g : Fin (2 ^ μ_out)) (sl : ℕ) : ℕ :=
              if isFrozen v then 0
              else ∑ m : Fin A,
                if (greedyAssign sub v g sl m).isSome then packHalfCount sub v g sl m.1 else 0
            let numPairs (sub : SubParam) : ℕ :=
              ∑ v : Fin H, ∑ g : Fin (2 ^ μ_out), ∑ sl : Fin (2 * r), numPairsCol sub v g sl.1
            let ttIntHalf (sub : SubParam) : ℕ :=
              let α := sub.1; let φ := bitsToNat sub.2.1; let b₀ := sub.2.2
              ∑ e ∈ Finset.univ.filter (fun e => isActEdge e = true ∧ src e = dst e ∧
                  (shiftHi e).1 = 0 ∧ bitParity ϱ (φ &&& (shiftLo e).1) = false),
                ∑ g : Fin (2 ^ μ_out), ∑ i : Fin r,
                  let i' : Fin r := ⟨i.1 ^^^ (shiftLo e).1, Nat.xor_lt_two_pow i.2 (shiftLo e).2⟩
                  if affineColor ϱ φ b₀ i.1 = true ∧
                     colSlotOf α (src e) g i = colSlotOf α (src e) g i' then
                    width e (xOf g i)
                  else 0
            let savedHalf (sub : SubParam) : ℕ :=
              ttIntHalf sub + numPairs sub * u
            let originPos (v' : Fin (3 * r * H)) : Fin H :=
              ⟨v'.1 / (3 * r), Nat.div_lt_of_lt_mul v'.2⟩
            let isFrozen_out (v' : Fin (3 * r * H)) : Bool := isFrozen (originPos v')
            let frozenPos_out (sub : SubParam) (vx : FrozenOcc) :
                Fin (3 * r * H) × (Fin μ_out → Bool) :=
              let v := vx.1.1
              let g : Fin (2 ^ μ_out) := ⟨bitsToNat (highBits vx.1.2), bitsToNat_lt _⟩
              let i : Fin r := ⟨bitsToNat (lowBits vx.1.2), bitsToNat_lt _⟩
              let sl := colSlotOf sub.1 v g i
              (⟨v.1 * (3 * r) + min sl (3 * r - 1),
                Nat.lt_of_lt_of_eq
                  (Nat.lt_of_lt_of_le
                    (Nat.lt_of_lt_of_eq
                      (Nat.add_lt_add_left
                        (Nat.lt_of_le_of_lt (Nat.min_le_right sl (3 * r - 1))
                          (Nat.sub_lt (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)) Nat.zero_lt_one))
                        (v.1 * (3 * r)))
                      (Nat.add_one_mul v.1 (3 * r)).symm)
                    (Nat.mul_le_mul_right (3 * r) v.2))
                  (Nat.mul_comm H (3 * r))⟩,
               highBits vx.1.2)
            -- Static output host graph (independent of `b` and `x'`!), plus per-branch
            -- cell contractions & atomic wires matching `greedyAssign` and unanimous `takeCol`
            ∃ (E_out : Fin (r - 1) → ℕ) (D_full_out : ℕ)
              (src_out dst_out : ∀ α, Fin (E_out α) → Fin (3 * r * H))
              (shift_out : ∀ α, Fin (E_out α) → (Fin μ_out → Bool))
              (width_out : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (E_out sub.1) → (Fin μ_out → Bool) → ℕ)
              (takeCol : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin H → Fin (2 ^ μ_out) → Fin (2 * r) → Fin A → Bool)
              (cellNumIn : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellInList : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIn sub b v' x') → Fin H × (Fin μ → Bool))
              (cellNumAux : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAuxType : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAux sub b v' x') → Fin numGad × Fin 6)
              (cellNumIntBundles : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellIntBundleWidth : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIntBundles sub b v' x') → ℕ)
              -- Atomic outer wires (for both Part (1) edge-concatenation and Part (2) fanout-`≤ 2` bundles)
              (numAtomOuter : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → ℕ)
              (atomWidth : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → ℕ)
              (atomSrc atomDst : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) →
                Fin (3 * r * H) × (Fin μ_out → Bool))
              (atomHostEdge : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → Fin (E_out sub.1))
              (atomEdgeOff : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), Fin (numAtomOuter sub b) → ℕ)
              (cellNumAtt : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) → Fin (3 * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAtt : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAtt sub b v' x') → Fin 7 → ℕ),
              let cellOfIn (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v : Fin H) (x : Fin μ → Bool) : Fin (3 * r * H) × (Fin μ_out → Bool) :=
                let g : Fin (2 ^ μ_out) := ⟨bitsToNat (highBits x), bitsToNat_lt _⟩
                let i : Fin r := ⟨bitsToNat (lowBits x), bitsToNat_lt _⟩
                let sl := colSlotOf sub.1 v g i
                let mkPos (v₀ : Fin H) (s₀ : ℕ) : Fin (3 * r * H) :=
                  ⟨v₀.1 * (3 * r) + min s₀ (3 * r - 1),
                    Nat.lt_of_lt_of_eq
                      (Nat.lt_of_lt_of_le
                        (Nat.lt_of_lt_of_eq
                          (Nat.add_lt_add_left
                            (Nat.lt_of_le_of_lt (Nat.min_le_right s₀ (3 * r - 1))
                              (Nat.sub_lt (Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.two_pow_pos ϱ)) Nat.zero_lt_one))
                            (v₀.1 * (3 * r)))
                          (Nat.add_one_mul v₀.1 (3 * r)).symm)
                        (Nat.mul_le_mul_right (3 * r) v₀.2))
                      (Nat.mul_comm H (3 * r))⟩
                if isZeroAct v g i then
                  (mkPos v (2 * r + (αPerm sub.1 i).1), highBits x)
                else if affineColor ϱ (bitsToNat sub.2.1) sub.2.2 i.1 = false then
                  let m := packIdx sub v g i
                  if hsm : sl < 2 * r ∧ m < A then
                    Option.elim (greedyAssign sub v g sl ⟨m, hsm.2⟩)
                      (mkPos v sl, highBits x)
                      fun ro =>
                        if takeCol sub b v g ⟨sl, hsm.1⟩ ⟨m, hsm.2⟩ then
                          Option.elim (slotTarget sub.1 v g sl ro.1)
                            (mkPos v sl, highBits x)
                            fun tgt => (mkPos tgt.1 tgt.2.2, natToBits tgt.2.1.1)
                        else (mkPos v sl, highBits x)
                  else (mkPos v sl, highBits x)
                else (mkPos v sl, highBits x)
              let isActEdge_out (α : Fin (r - 1)) (e' : Fin (E_out α)) : Bool :=
                !isFrozen_out (src_out α e') && !isFrozen_out (dst_out α e')
              let outWidth_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => src_out sub.1 e' = v'), width_out sub b e' x'
              let inWidth_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => dst_out sub.1 e' = v'),
                  width_out sub b e' (xorVec x' (shift_out sub.1 e'))
              let X_out (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => isActEdge_out sub.1 e' = true),
                  ∑ x' : Fin μ_out → Bool, width_out sub b e' x'
              let OutPort (sub : SubParam) (b : Fin (numGad ^ numPairs sub))
                  (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool) :=
                (Σ' (e' : Fin (E_out sub.1)) (_ : src_out sub.1 e' = v'),
                  Fin (width_out sub b e' x')) ⊕
                (Σ' (e' : Fin (E_out sub.1)) (_ : dst_out sub.1 e' = v'),
                  Fin (width_out sub b e' (xorVec x' (shift_out sub.1 e'))))
              ∃ (inPortWireOut : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn sub b v' x')) (e : Fin E),
                  src e = (cellInList sub b v' x' q).1 →
                  Fin (width e (cellInList sub b v' x' q).2) →
                  (Σ ib : Fin (cellNumIntBundles sub b v' x'),
                    Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
                (inPortWireIn : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn sub b v' x')) (e : Fin E),
                  dst e = (cellInList sub b v' x' q).1 →
                  Fin (width e (xorVec (cellInList sub b v' x' q).2 (shift e))) →
                  (Σ ib : Fin (cellNumIntBundles sub b v' x'),
                    Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
                (auxPortWire : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (a : Fin (cellNumAux sub b v' x')),
                  Fin (siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2) →
                  (Σ ib : Fin (cellNumIntBundles sub b v' x'),
                    Fin (cellIntBundleWidth sub b v' x' ib)) ⊕ OutPort sub b v' x')
                (tetherOut : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out sub vx = (v', x') →
                  (e : Fin E) → src e = vx.1.1 → Fin (width e vx.1.2) →
                  OutPort sub b v' x')
                (tetherIn : ∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)) (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out sub vx = (v', x') →
                  (e : Fin E) → dst e = vx.1.1 → Fin (width e (xorVec vx.1.2 (shift e))) →
                  OutPort sub b v' x')
                (tetherOutSlice : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                  (vx : FrozenOcc) → (e : Fin E) → src e = vx.1.1 → Fin (E_out sub.1) × ℕ)
                (tetherInSlice : ∀ (sub : SubParam), Fin (numGad ^ numPairs sub) →
                  (vx : FrozenOcc) → (e : Fin E) → dst e = vx.1.1 → Fin (E_out sub.1) × ℕ),
                -- (1) Static host-graph structural bounds (independent of `b`)
                Nat.log 2 (2 * D_full_out) ≤ c_nabla_sub * Nat.log 2 (2 * D_full) ∧
                (∀ α,
                  (∀ e', ¬(isFrozen_out (src_out α e') = true ∧ isFrozen_out (dst_out α e') = true)) ∧
                  (∀ v', isFrozen_out v' = false →
                    (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ src_out α e' = v')).card +
                    (Finset.univ.filter (fun e' => isActEdge_out α e' = true ∧ dst_out α e' = v')).card ≤ c_deg) ∧
                  (∀ v',
                    (Finset.univ.filter (fun e' => src_out α e' = v')).card +
                    (Finset.univ.filter (fun e' => dst_out α e' = v')).card ≤ D_full_out) ∧
                  (∀ e', graphDistLe 3 (originPos (src_out α e')) (originPos (dst_out α e')))) ∧
                -- (2) Uniform per-branch structural, cell, atomic-wire, and frozen-slice bounds
                (∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)),
                  (∀ e' x', isActEdge_out sub.1 e' = true → z ∣ width_out sub b e' x') ∧
                  ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                    ∀ e' x', width_out sub b e' x' = 0 ∨ z ≤ width_out sub b e' x') ∧
                  -- Atomic outer wire consistency with host edges & fanout `≤ 2`
                  (∀ a : Fin (numAtomOuter sub b),
                    0 < atomWidth sub b a ∧
                    atomSrc sub b a ≠ atomDst sub b a ∧
                    (atomSrc sub b a).1 = src_out sub.1 (atomHostEdge sub b a) ∧
                    (atomDst sub b a).1 = dst_out sub.1 (atomHostEdge sub b a) ∧
                    (atomDst sub b a).2 =
                      xorVec (atomSrc sub b a).2 (shift_out sub.1 (atomHostEdge sub b a)) ∧
                    atomEdgeOff sub b a + atomWidth sub b a ≤
                      width_out sub b (atomHostEdge sub b a) (atomSrc sub b a).2) ∧
                  (∀ (e' : Fin (E_out sub.1)) (x' : Fin μ_out → Bool),
                    width_out sub b e' x' =
                      ∑ a ∈ Finset.univ.filter (fun a : Fin (numAtomOuter sub b) =>
                          atomHostEdge sub b a = e' ∧ (atomSrc sub b a).2 = x'),
                        atomWidth sub b a) ∧
                  (∀ a : Fin (numAtomOuter sub b),
                    (Finset.univ.filter fun c : Σ (v' : Fin (3 * r * H)) (x' : Fin μ_out → Bool),
                        Fin (cellNumAtt sub b v' x') =>
                      cellAtt sub b c.1 c.2.1 c.2.2 5 = 1 ∧
                      cellAtt sub b c.1 c.2.1 c.2.2 6 = a.1).card ≤ 2) ∧
                  -- Frozen preservation, contiguous tether slices, and load bounds
                  (∀ vx : FrozenOcc,
                    originPos (frozenPos_out sub vx).1 = vx.1.1 ∧
                    (frozenPos_out sub vx).2 = highBits vx.1.2) ∧
                  (∀ v' x', isFrozen_out v' = true →
                    let grp := Finset.univ.filter (fun vx : FrozenOcc =>
                      frozenPos_out sub vx = (v', x'))
                    (∑ vx ∈ grp, loadNat vx.1.1 vx.1.2) ≤ A * S_scale * B ∧
                    outWidth_out sub b v' x' + inWidth_out sub b v' x' ≤
                      ∑ vx ∈ grp,
                        ((∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ src e = vx.1.1),
                          width e vx.1.2) +
                        (∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ dst e = vx.1.1),
                          width e (xorVec vx.1.2 (shift e))))) ∧
                  (∀ v' x' (vx : FrozenOcc) (hvx : frozenPos_out sub vx = (v', x'))
                     (e : Fin E) (he : src e = vx.1.1) (bit : Fin (width e vx.1.2)),
                    let sl := tetherOutSlice sub b vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherOut sub b v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  (∀ v' x' (vx : FrozenOcc) (hvx : frozenPos_out sub vx = (v', x'))
                     (e : Fin E) (he : dst e = vx.1.1) (bit : Fin (width e (xorVec vx.1.2 (shift e)))),
                    let sl := tetherInSlice sub b vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherIn sub b v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  -- Active partition, load, aux-arity, and attachment bounds
                  (∀ v₀ x₀, isFrozen v₀ = false →
                    isFrozen_out (cellOfIn sub b v₀ x₀).1 = false ∧
                    ∃! q : Fin (cellNumIn sub b (cellOfIn sub b v₀ x₀).1
                        (cellOfIn sub b v₀ x₀).2),
                      cellInList sub b (cellOfIn sub b v₀ x₀).1
                        (cellOfIn sub b v₀ x₀).2 q = (v₀, x₀)) ∧
                  (∀ v' x', isFrozen_out v' = false →
                    outWidth_out sub b v' x' + inWidth_out sub b v' x' ≤ c_B_sub * B ∧
                    (∑ q : Fin (cellNumIn sub b v' x'),
                      loadNat (cellInList sub b v' x' q).1 (cellInList sub b v' x' q).2) ≤
                      2 * A * S_scale * B ∧
                    (∑ a : Fin (cellNumAux sub b v' x'),
                      siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2) ≤
                      c_B_sub * B ∧
                    (∑ ib : Fin (cellNumIntBundles sub b v' x'),
                      cellIntBundleWidth sub b v' x' ib) ≤ c_B_sub * B ∧
                    cellNumAux sub b v' x' ≤ c_B_sub * (B / u) ∧
                    cellNumIntBundles sub b v' x' ≤ c_B_sub * (B / u) ∧
                    ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                      cellNumIn sub b v' x' ≤ c_B_sub * (B / u) ∧
                      cellNumAtt sub b v' x' ≤ c_B_sub * (B / u)) ∧
                    (∀ q : Fin (cellNumIn sub b v' x'),
                      let vx := cellInList sub b v' x' q
                      isFrozen vx.1 = false ∧
                      cellOfIn sub b vx.1 vx.2 = (v', x') ∧
                      graphDistLe 1 (originPos v') vx.1) ∧
                    (∀ ib : Fin (cellNumIntBundles sub b v' x'),
                      (Finset.univ.filter fun j : Fin (cellNumAtt sub b v' x') =>
                        cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = ib.1).card ≤ 2) ∧
                    -- Attachment field bounds, soundness, and uniqueness
                    (∀ j : Fin (cellNumAtt sub b v' x'),
                      cellAtt sub b v' x' j 0 ≤ 1 ∧
                      (cellAtt sub b v' x' j 0 = 0 →
                        cellAtt sub b v' x' j 1 < cellNumIn sub b v' x' ∧
                        cellAtt sub b v' x' j 2 < E ∧ cellAtt sub b v' x' j 3 ≤ 1) ∧
                      (cellAtt sub b v' x' j 0 = 1 →
                        cellAtt sub b v' x' j 1 < cellNumAux sub b v' x') ∧
                      cellAtt sub b v' x' j 4 ≤ 5 * B ∧
                      cellAtt sub b v' x' j 5 ≤ 1 ∧
                      (cellAtt sub b v' x' j 5 = 0 →
                        cellAtt sub b v' x' j 6 < cellNumIntBundles sub b v' x') ∧
                      (cellAtt sub b v' x' j 5 = 1 →
                        cellAtt sub b v' x' j 6 < numAtomOuter sub b)) ∧
                    (∀ (q : Fin (cellNumIn sub b v' x')) (e : Fin E)
                       (he : src e = (cellInList sub b v' x' q).1)
                       (bit : Fin (width e (cellInList sub b v' x' q).2)),
                      ∃ j : Fin (cellNumAtt sub b v' x'),
                        cellAtt sub b v' x' j 0 = 0 ∧ cellAtt sub b v' x' j 1 = q.1 ∧
                        cellAtt sub b v' x' j 2 = e.1 ∧ cellAtt sub b v' x' j 3 = 0 ∧
                        cellAtt sub b v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut sub b v' x' q e he bit)
                          (fun p =>
                            cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt sub b v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                              cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1)
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1))) ∧
                    (∀ (q : Fin (cellNumIn sub b v' x')) (e : Fin E)
                       (he : dst e = (cellInList sub b v' x' q).1)
                       (bit : Fin (width e (xorVec (cellInList sub b v' x' q).2 (shift e)))),
                      ∃ j : Fin (cellNumAtt sub b v' x'),
                        cellAtt sub b v' x' j 0 = 0 ∧ cellAtt sub b v' x' j 1 = q.1 ∧
                        cellAtt sub b v' x' j 2 = e.1 ∧ cellAtt sub b v' x' j 3 = 1 ∧
                        cellAtt sub b v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn sub b v' x' q e he bit)
                          (fun p =>
                            cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt sub b v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                              cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1)
                                (fun p => p.1 = atomHostEdge sub b ao ∧ p.2.2.1 = atomEdgeOff sub b ao + off.1))) ∧
                    (∀ (a : Fin (cellNumAux sub b v' x'))
                       (p : Fin (siteArity z (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2)),
                      ∃ j : Fin (cellNumAtt sub b v' x'),
                        cellAtt sub b v' x' j 0 = 1 ∧ cellAtt sub b v' x' j 1 = a.1 ∧
                        cellAtt sub b v' x' j 4 ≤ p.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire sub b v' x' a p)
                          (fun q =>
                            cellAtt sub b v' x' j 5 = 0 ∧ cellAtt sub b v' x' j 6 = q.1.1 ∧
                            p.1 = cellAtt sub b v' x' j 4 + q.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter sub b)) (off : Fin (atomWidth sub b ao)),
                              cellAtt sub b v' x' j 5 = 1 ∧ cellAtt sub b v' x' j 6 = ao.1 ∧
                              p.1 = cellAtt sub b v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun q => q.1 = atomHostEdge sub b ao ∧ q.2.2.1 = atomEdgeOff sub b ao + off.1)
                                (fun q => q.1 = atomHostEdge sub b ao ∧ q.2.2.1 = atomEdgeOff sub b ao + off.1)))) ∧
                  -- Global aux arity bound `≤ 6 * X`
                  (∑ v' ∈ Finset.univ.filter (fun v' => isFrozen_out v' = false),
                    ∑ x' : Fin μ_out → Bool,
                      ∑ a : Fin (cellNumAux sub b v' x'),
                        siteArity z (cellAuxType sub b v' x' a).1
                          (cellAuxType sub b v' x' a).2) ≤ 6 * X) ∧
                -- (3) Exact value preservation for EVERY `(K, ι, extDeg, table, sub, ext)`
                (∀ (K : Type) [Field K] (ι : k →+* K)
                  (extDeg : Fin H → (Fin μ → Bool) → ℕ)
                  (_hext : ∀ v x, isFrozen v = false → extDeg v x = 0)
                  (table : ∀ (v : Fin H) (x : Fin μ → Bool),
                    (Fin (extDeg v x) → Bool) →
                    ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
                    ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
                  (sub : SubParam) (ext : ∀ v x, Fin (extDeg v x) → Bool),
                  (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
                    ∏ v : Fin H, ∏ x : Fin μ → Bool,
                      table v x (ext v x)
                        (fun e _ bit => assign e x bit)
                        (fun e _ bit => assign e (xorVec x (shift e)) bit)) =
                  ∑ b : Fin (numGad ^ numPairs sub),
                    ∑ assign' : (e' : Fin (E_out sub.1)) → (x' : Fin μ_out → Bool) →
                        Fin (width_out sub b e' x') → Bool,
                      ∏ v' : Fin (3 * r * H), ∏ x' : Fin μ_out → Bool,
                        if isFrozen_out v' then
                          ∏ vx ∈ (Finset.univ.filter (fun vx : FrozenOcc =>
                              frozenPos_out sub vx = (v', x'))).attach,
                            table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (tetherOut sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                  (fun p => assign' p.1 x' p.2.2)
                                  (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2))
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (tetherIn sub b v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                  (fun p => assign' p.1 x' p.2.2)
                                  (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2))
                        else
                          ∑ intA : (ib : Fin (cellNumIntBundles sub b v' x')) →
                              Fin (cellIntBundleWidth sub b v' x' ib) → Bool,
                            (∏ q : Fin (cellNumIn sub b v' x'),
                              let vx := cellInList sub b v' x' q
                              table vx.1 vx.2 (fun _ => false)
                                (fun e he bit =>
                                  Sum.casesOn (motive := fun _ => Bool) (inPortWireOut sub b v' x' q e he bit)
                                    (fun p => intA p.1 p.2)
                                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                      (fun p => assign' p.1 x' p.2.2)
                                      (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2)))
                                (fun e he bit =>
                                  Sum.casesOn (motive := fun _ => Bool) (inPortWireIn sub b v' x' q e he bit)
                                    (fun p => intA p.1 p.2)
                                    (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                      (fun p => assign' p.1 x' p.2.2)
                                      (fun p => assign' p.1 (xorVec x' (shift_out sub.1 p.1)) p.2.2)))) *
                            (∏ a : Fin (cellNumAux sub b v' x'),
                              ι (gadTab z (Nat.div_pos (Nat.le_of_dvd hu_pos hb_dvd) (Nat.mul_pos (Nat.zero_lt_succ 1) hb_gad))
                                (cellAuxType sub b v' x' a).1 (cellAuxType sub b v' x' a).2 fun p =>
                                Sum.casesOn (motive := fun _ => Bool) (auxPortWire sub b v' x' a p)
                                  (fun q => intA q.1 q.2)
                                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                    (fun q => assign' q.1 x' q.2.2)
                                    (fun q => assign' q.1 (xorVec x' (shift_out sub.1 q.1)) q.2.2))))) ∧
                -- (4) Worst-branch expected wire-width contraction via pure-`ℕ` `savedHalf sub`
                (∀ (sub : SubParam) (b : Fin (numGad ^ numPairs sub)), (X_out sub b : ℝ) ≤ (X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ)) ∧
                ((∑ sub : SubParam, ((X : ℝ) - ((2 - lam) / 2) * (savedHalf sub : ℝ))) /
                  (Fintype.card SubParam : ℝ) ≤
                  ρ_sub * (X : ℝ) + 2 * (T : ℝ) + Z_q + σ + 2 * E_extra) := by
  sorry

end SimpleOmega94
