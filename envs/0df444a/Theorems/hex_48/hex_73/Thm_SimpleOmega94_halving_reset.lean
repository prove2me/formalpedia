-- Prove2me | Theorems.hex_48.hex_73.Thm_SimpleOmega94_halving_reset
-- name    : SimpleOmega94.halving_reset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:35:56.429289+00:00
-- url     : https://prove2.me/theorems/48737c71-c057-5446-9077-b0c3f3879485
-- title:
--   Proposition 7.4 Degree-Reset Pass: Rotor-Tree Coarsening and Active Degree Reduction to 3
-- statement:
--   We establish Steps 2 and 3 of Proposition 7.4 (the pure computable degree-reset pass) over an arbitrary extension field $K / k$:
--
--   Let $k$ be a field equipped with a wide-routing rotor family $\mathcal{R} : \mathrm{TensorNet}_k\bigl(2^y (y + 2 w_0)\bigr)$ of size at most $C_{\mathrm{rot}} \cdot 2^y w_0 y^\zeta$ implementing the permutation-tagging function $\mathrm{Tag}(y, w_0)$ (for $y \ge 1$, $w_0 \ge y^a$, $a \ge 2$), and let $\Delta \ge 1$ be an initial active degree bound. Then there exist a single fixed trivalent rotor $\mathcal{R}$ and explicit constants $c_{H,\mathrm{res}}, c_{B,\mathrm{res}}, c_{\mathrm{res}} \ge 1$ (depending only on $a, \Delta, \mathrm{size}(\mathcal{R})$) together with a shared dictionary of $3 + |\mathrm{Verts}(\mathcal{R})|$ auxiliary $k$-tables (constant-$0$, constant-$1$, identity wire, and $u$-fold port-grouped copies of $\mathcal{R}$'s vertex tables, each of arity at most $3 u$ and volume at most $4 u$) such that for every open masked network on $H$ positions and $N_b = 2^\mu$ blocks (with active degree $\le \Delta$, full degree $\le D_{\mathrm{full}}$, bundle widths divisible by $u \le B$, dyadic step $r = 2^\varrho \ge c_{\mathrm{res}}$ with $\varrho \le \mu$, and slack $\sigma \ge c_{\mathrm{res}} H 2^\mu B / r$):
--
--   For every dual-Fourier mixing automorphism index $\mathrm{idx} \in \mathrm{Fin}\,\mathrm{numH}$ ($\mathrm{numH} = \mathrm{explMixNumH}(\mu, \varrho) \le 16 \mu^2 r^2$), there is a zero-branching output masked network $M_{\mathrm{idx}}$ on $H_{\mathrm{out}} = c_{H,\mathrm{res}} r H$ positions and $\mu_{\mathrm{out}} = \mu - \varrho$ blocks (each block grouping a coset of $r = 2^\varrho$ input blocks) satisfying:
--
--   1. **Uniform structural and cell-code bounds:** For every $\mathrm{idx} \in \mathrm{Fin}\,\mathrm{numH}$, $M_{\mathrm{idx}}$ has no frozen–frozen edges, **active degree at most $3$**, full degree $D_{\mathrm{full,out}}$ satisfying $\log_2(2 D_{\mathrm{full,out}}) \le 270 \log_2(2 D_{\mathrm{full}})$, bundle widths divisible by $u$, host-graph locality $\le 1$ and member-to-cell locality $0$, preserved verbatim frozen tables with contiguous tether slices and frozen load $\le 2 F S_{\mathrm{scale}} B$, active cell load $\le 3 F S_{\mathrm{scale}} B$, active outer/aux/internal widths $\le c_{B,\mathrm{res}} B$, member/aux/internal-bundle/attachment counts $\le c_{B,\mathrm{res}} (B / u)$, internal and outer bundle fanout $\le 2$, and sound unique attachments.
--
--   2. **Exact value preservation:** Over every extension field $K$ with ring homomorphism $\iota : k \to K$ and for every external assignment $\mathrm{ext}$, the contracted value of $M_{\mathrm{idx}}$ equals the contracted value of the input masked network identically for every $\mathrm{idx} \in \mathrm{Fin}\,\mathrm{numH}$.
--
--   3. **Deterministic and average active wire-width bounds:** Denoting by $\mathrm{badLoadNat}(\mathrm{idx})$ the computable total load lying on marked high-load base subcubes under automorphism $\Theta_{\mathrm{idx}}$ and by $M_{\mathrm{real}} = (\sum_{v, x} \mathrm{loadNat}(v, x)) / S_{\mathrm{scale}}$ the total input load, every $\mathrm{idx}$ satisfies
--      $$X_{\mathrm{out}}(\mathrm{idx}) \le \bigl(44\, C_{\mathrm{rot}}\, y^\zeta + 88(h_{\mathrm{row}} + 2) + 1\bigr)(M_{\mathrm{real}} + \sigma) + W_{\mathrm{det}} \cdot \frac{\mathrm{badLoadNat}(\mathrm{idx})}{S_{\mathrm{scale}}},$$
--      and averaging uniformly over $\mathrm{idx} \in \mathrm{Fin}\,\mathrm{numH}$ gives
--      $$\frac{1}{\mathrm{numH}} \sum_{\mathrm{idx}} X_{\mathrm{out}}(\mathrm{idx}) \le 200\bigl(1 + C_{\mathrm{rot}}\, y^\zeta + h_{\mathrm{row}}\bigr)(M_{\mathrm{real}} + \sigma).$$
--
--   This theorem accomplishes the degree-reduction and block-coarsening reset step of Proposition 7.4, restoring active degree $\le 3$ after $T_{\mathrm{sub}}$ halving subrounds while controlling both average wire width and exact cell-code complexity.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step 2 & Step 3 of Proposition 7.4 (Pure computable degree-reset pass over any `K / k`):**
Given a wide-routing rotor family `(ζ, a, C_rot, hRotor)` over `k` (extracted once from
`halving_tensor_engine` Clause (3)) and an initial active degree bound `Δ ≥ 1`, produces ONE fixed
trivalent rotor `ℛ : TensorNet k (2^y * (y + 2 * w₀))` and explicit constants `c_H_res, c_B_res`
depending ONLY on `(a, Δ, ℛ.size)` such that for EVERY open masked network
`(H, E, μ, ϱ, D_full, B, u, S_scale, σ, isFrozen, src, dst, shift, width, loadNat, actInc, tethInc)`
satisfying the same interface as `halving_subround` and `halving_reset_prep`:

Exposes the exact pure-`ℕ`/`Bool` dual-Fourier parameter space `idx : Fin numH` (`numH = explMixNumH μ ϱ`),
the exact computable bad-base load objective `badLoadNat idx`, the shared auxiliary `k`-table
dictionary (`const0Tab u`, `const1Tab u`, `idWireTab u`, and port-grouped `u`-powers of `ℛ.table r_v`, all of
arity `≤ 3 * u` and `netVol k ≤ 4 * u`), and for each `idx : Fin numH` an output masked network on
`H_out = c_H_res * r * H` positions and `μ_out = μ - ϱ` blocks (zero gadget branching!) satisfying:
1. **Uniform structural bounds** for EVERY `idx : Fin numH`:
   no frozen--frozen edges, active degree **`≤ 3`**, full degree `≤ D_full_out` with
   `Nat.log 2 (2 * D_full_out) ≤ 270 * Nat.log 2 (2 * D_full)`, unit `u` preserved (`u ∣ width_out`),
   host-graph locality `≤ 1`, member-to-cell locality `0`, frozen load `≤ 2 * F * S_scale * B` with
   verbatim frozen tables and contiguous `tetherOutSlice`/`tetherInSlice`, active cell load
   `≤ 3 * F * S_scale * B`, active outer width / aux arity / internal bundle width `≤ c_B_res * B`,
   aux count / internal bundle count / member count / attachment count `≤ c_B_res * (B / u)` (under
   the `0 ∨ u ≤ width` guard), internal/outer bundle fanout `≤ 2`, and attachment soundness + uniqueness.
2. **Exact value preservation** over ANY extension field `K` (`ι : k →+* K`) for EVERY `idx`,
   `extDeg`, `table`, and `ext`.
3. **Deterministic per-`idx` wire-width bound & expectation bound:**
   - `∀ idx, (X_out idx : ℝ) ≤ (44 * C_rot * (y : ℝ)^ζ + 88 * ((h_row + 2 : ℕ) : ℝ) + 1) * (M_real + σ) + (W_det : ℝ) * ((badLoadNat idx : ℝ) / (S_scale : ℝ))`, and
   - `(∑ idx : Fin numH, (X_out idx : ℝ)) / (numH : ℝ) ≤ 200 * (1 + C_rot * (y : ℝ)^ζ + (h_row : ℝ)) * (M_real + σ)`. -/
theorem halving_reset
    (k : Type) [Field k]
    (ζ : ℝ) (a : ℕ) (C_rot : ℝ)
    (_hζ : 0 < ζ) (ha : 2 ≤ a) (hC_rot : 0 < C_rot)
    (hRotor : ∀ y w₀ : ℕ, 1 ≤ y → y ^ a ≤ w₀ →
      ∃ ℛ : TensorNet k (2 ^ y * (y + 2 * w₀)),
        ℛ.isTrivalent ∧
        ℛ.eval = tagFun k y w₀ ∧
        (ℛ.size : ℝ) ≤ C_rot * (2 ^ y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
        ∀ (K : Type) [Field K] (ι : k →+* K) (u : ℕ) (_hu : 1 ≤ u)
          (π : Equiv.Perm (Fin (2 ^ y)))
          (inPay outPay : Fin (2 ^ y) → Fin w₀ → Fin u → Bool),
          (∑ intA : Fin ℛ.numIntEdges → Fin u → Bool,
            ∏ v : Fin ℛ.numVerts,
              ι (tensorPowFun u (ℛ.table v) fun p =>
                let pr := finProdFinEquiv.symm p
                Sum.casesOn (motive := fun _ => Bool) (ℛ.wire v pr.2)
                  (fun ie => intA ie pr.1)
                  (fun extBit =>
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
                              (Nat.add_assoc y w₀ w₀).symm))⟩ pr.1))) =
            if ∀ (aIdx : Fin (2 ^ y)) (b : Fin w₀) (q : Fin u),
                outPay (π aIdx) b q = inPay aIdx b q then (1 : K) else 0) :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let natToBits {n : ℕ} (m : ℕ) : Fin n → Bool := fun i => Nat.testBit m i.1
    let polyMulLoop (a b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) fun n ih acc =>
        ih (if Nat.testBit a n then acc ^^^ (b <<< n) else acc)
    let polyMulBits (a b : ℕ) : ℕ :=
      polyMulLoop a b (Nat.log 2 a + 1) 0
    let polyRemLoop (b : ℕ) : ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => a) fun step ih a =>
        let db := Nat.log 2 b
        ih (if Nat.testBit a (db + step) then a ^^^ (b <<< step) else a)
    let polyRemBits (a b : ℕ) : ℕ :=
      if b = 0 then a else polyRemLoop b (Nat.log 2 a + 1 - Nat.log 2 b) a
    let polyMulModBits (P a b : ℕ) : ℕ :=
      polyRemBits (polyMulBits a b) P
    let isIrredPolyBits (d P : ℕ) : Bool :=
      decide (2 ^ d ≤ P ∧ P < 2 ^ (d + 1)) &&
        (List.range (2 ^ (d / 2 + 1))).all
          (fun Q => if Q < 2 then true else decide (polyRemBits P Q ≠ 0))
    let irredPoly (d : ℕ) : ℕ :=
      Option.elim ((List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)))
        0 (fun c => 2 ^ d + c)
    let bitParity : ℕ → ℕ → Bool :=
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) fun n ih m =>
        xor (ih m) (Nat.testBit m n)
    let polyMulTransBits (d P c z : ℕ) : ℕ :=
      ∑ k ∈ Finset.range d,
        if bitParity d (polyMulModBits P c (1 <<< k) &&& z) then 2 ^ k else 0
    let polyPowModBits (P α : ℕ) : ℕ → ℕ :=
      Nat.rec 1 fun _ ih => polyMulModBits P ih α
    let mixTheta (μ ρ' P L v α x : ℕ) : ℕ :=
      let x0 := x % 2 ^ ρ'
      let y0 := polyMulTransBits ρ' P v x0
      let yHi :=
        (List.range (L - 1)).foldl
          (fun acc m' =>
            let m := m' + 1
            let shift := m * ρ'
            let mask := polyMulTransBits ρ' P (polyPowModBits P α m) x0
            acc ^^^ (mask <<< shift)) ((x >>> ρ') <<< ρ')
      (yHi ^^^ y0) % 2 ^ μ
    let explMixRhoPrime (μ ϱ : ℕ) : ℕ :=
      min μ (Nat.clog 2 (2 * μ * 2 ^ ϱ))
    let explMixL (μ ϱ : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      (μ + ρ' - 1) / ρ'
    let explMixNumH (μ ϱ : ℕ) : ℕ :=
      let Q := 2 ^ explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      (Q - 1) * (if L = 1 then 1 else Q)
    let mixThetaIdx (μ ϱ idx x : ℕ) : ℕ :=
      let ρ' := explMixRhoPrime μ ϱ
      let L := explMixL μ ϱ
      let Q := 2 ^ ρ'
      let P := irredPoly ρ'
      let A := if L = 1 then 1 else Q
      let v := idx / A + 1
      let α := idx % A
      mixTheta μ ρ' P L v α x
    let K_rc (sMax : ℕ) : ℕ := sMax + 1 + 2 ^ (sMax + 1)
    let const0Tab (u : ℕ) : (Fin u → Bool) → k := fun x =>
      if ∀ i : Fin u, x i = false then 1 else 0
    let const1Tab (u : ℕ) : (Fin u → Bool) → k := fun x =>
      if ∀ i : Fin u, x i = true then 1 else 0
    let idWireTab (u : ℕ) : (Fin (2 * u) → Bool) → k := fun x =>
      if ∀ i : Fin u,
        x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left u (Nat.zero_lt_two))⟩ =
        x ⟨u + i.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left i.2 u) (Nat.two_mul u).symm⟩
      then 1 else 0
    ∀ Δ : ℕ, 1 ≤ Δ →
      let s_c : ℕ := 64 * Nat.clog 2 (2 * Δ)
      let K_1 : ℕ := Δ * 2 ^ (s_c / 2)
      let y : ℕ := Nat.clog 2 (16 * K_1 + 2)
      let Y : ℕ := 2 ^ y
      let w₀ : ℕ := y ^ a
      let h_row : ℕ := max 1 (Nat.clog 2 w₀)
      let h_rc : ℕ := max 1 (Nat.clog 2 (K_rc s_c))
      let h_bad : ℕ := max 1 (Nat.clog 2 (Δ * K_rc s_c))
      let W_det : ℕ := 2 * h_bad + y + h_rc + 4
      let m_f : ℕ := Nat.clog 2 (2 * Y ^ 2 * w₀ + 18 * W_det * K_1 ^ 2 + 1104 * W_det + 1)
      let fExp : ℕ := 8 * m_f
      let F : ℕ := 2 ^ fExp
      let c_res : ℕ := F
      ∃ ℛ : TensorNet k (Y * (y + 2 * w₀)),
        ℛ.isTrivalent ∧
        ℛ.eval = tagFun k y w₀ ∧
        (ℛ.size : ℝ) ≤ C_rot * (Y : ℝ) * (w₀ : ℝ) * (y : ℝ) ^ ζ ∧
        1 ≤ ℛ.numVerts ∧
        let c_H_res : ℕ :=
          2 + 1 + 2 * Y + ℛ.numVerts + 2 * Y * (2 ^ (h_row + 1) - 1) +
            Y * (2 ^ (y + 1) - 1) + Y * (2 ^ (h_rc + 1) - 1) + 2 * (2 ^ (h_bad + 1) - 1)
        let c_B_res : ℕ := 200 * F * (1 + ℛ.size)
        let numAuxTypes : ℕ := 3 + ℛ.numVerts
        let auxArity (u : ℕ) (t : Fin numAuxTypes) : ℕ :=
          if h3 : t.1 < 3 then (if t.1 = 2 then 2 * u else u)
          else ℛ.deg ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩ * u
        let auxTab (u : ℕ) (t : Fin numAuxTypes) : (Fin (auxArity u t) → Bool) → k :=
          if h3 : t.1 < 3 then
            if h2 : t.1 = 2 then
              fun x => idWireTab u (fun p => x (p.cast
                (((dif_pos h3 : auxArity u t = (if t.1 = 2 then 2 * u else u)).trans (if_pos h2)).symm)))
            else if t.1 = 1 then
              fun x => const1Tab u (fun p => x (p.cast
                (((dif_pos h3 : auxArity u t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
            else
              fun x => const0Tab u (fun p => x (p.cast
                (((dif_pos h3 : auxArity u t = (if t.1 = 2 then 2 * u else u)).trans (if_neg h2)).symm)))
          else
            fun x =>
              let rv : Fin ℛ.numVerts := ⟨t.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h3) t.2⟩
              ∏ q : Fin u, ℛ.table rv (fun p : Fin (ℛ.deg rv) =>
                x (Fin.cast (dif_neg h3 : auxArity u t = ℛ.deg rv * u).symm
                  ⟨p.1 * u + q.1,
                    Nat.lt_of_lt_of_le
                      (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.2 (p.1 * u)) (Nat.succ_mul p.1 u).symm)
                      (Nat.mul_le_mul_right u p.2)⟩))
        -- Shared auxiliary dictionary bounds (independent of the network)
        (∀ (u : ℕ), 1 ≤ u → ∀ (t : Fin numAuxTypes),
          auxArity u t ≤ 3 * u ∧ netVol k (auxTab u t) ≤ 4 * u) ∧
        ∀ (H E μ ϱ D_full B u S_scale : ℕ) (σ : ℝ),
          1 ≤ ϱ → ϱ ≤ μ → Δ ≤ D_full → 1 ≤ u → u ≤ B →
          1 ≤ S_scale → c_res ≤ 2 ^ ϱ →
          ((c_res * H * 2 ^ μ * B : ℕ) : ℝ) / ((2 ^ ϱ : ℕ) : ℝ) ≤ σ →
          ∀ (isFrozen : Fin H → Bool)
            (src dst : Fin E → Fin H)
            (shift : Fin E → (Fin μ → Bool))
            (width : Fin E → (Fin μ → Bool) → ℕ)
            (loadNat : Fin H → (Fin μ → Bool) → ℕ)
            (actInc : Fin H → Fin Δ → Option (Fin E × Bool))
            (tethInc : Fin H → Fin D_full → Option (Fin E × Bool)),
            let r : ℕ := 2 ^ ϱ
            let μ_out : ℕ := μ - ϱ
            let numH : ℕ := explMixNumH μ ϱ
            let s_teth : ℕ := 64 * Nat.clog 2 (4 * D_full)
            let isActEdge : Fin E → Bool := fun e => !isFrozen (src e) && !isFrozen (dst e)
            let isTether : Fin E → Bool := fun e => isFrozen (src e) != isFrozen (dst e)
            let stepOf : Fin E → ℕ := fun e => if isTether e then s_teth else s_c
            let outWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
              ∑ e ∈ Finset.univ.filter (fun e => src e = v), width e x
            let inWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
              ∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e (xorVec x (shift e))
            let M_real : ℝ :=
              (∑ v : Fin H, ∑ x : Fin μ → Bool, (loadNat v x : ℝ)) / (S_scale : ℝ)
            let θVal (idx : Fin numH) (x : ℕ) : ℕ := mixThetaIdx μ ϱ idx.1 x
            let baseExpInitNat (v : Fin H) : ℕ :=
              let sumL := ∑ x : Fin (2 ^ μ), loadNat v (natToBits x.1)
              ((List.range (ϱ + 1)).reverse.find? fun e =>
                decide (fExp ≤ e ∧ 2 ^ e * sumL ≤ F * S_scale * B * 2 ^ μ)).getD fExp
            let baseExpStepNat (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
              let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
                (fun e => eCur (dst e) + stepOf e / 2)
              (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
                (fun e => eCur (src e) + stepOf e / 2)
            let eV : Fin H → ℕ := Nat.iterate baseExpStepNat (ϱ + 1) baseExpInitNat
            let jV (v : Fin H) : ℕ := ϱ - eV v
            let subLoadNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : ℕ :=
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> (ϱ - j) = p),
                loadNat v (natToBits x.1)
            let baseMarkTableNat (idx : Fin numH) : ℕ → ℕ → Fin H → ℕ → Bool :=
              Nat.rec
                (fun _ v p => decide (subLoadNat idx v ϱ p > 2 * F * S_scale * B))
                (fun rem prev r' v p =>
                  if r' ≤ rem then prev r' v p
                  else
                    let j := ϱ - (rem + 1)
                    decide (subLoadNat idx v j p > 2 * F * S_scale * B) ||
                    prev rem v (2 * p) || prev rem v (2 * p + 1) ||
                    (List.finRange E).any fun e =>
                      let s := stepOf e
                      if 1 ≤ s ∧ s ≤ rem + 1 then
                        let τs := θVal idx (bitsToNat (shift e)) >>> (ϱ - (j + s))
                        (List.range (2 ^ s)).any fun q =>
                          let p' := ((p <<< s) ^^^ q) ^^^ τs
                          (decide (src e = v) && prev (rem + 1 - s) (dst e) p') ||
                          (decide (dst e = v) && prev (rem + 1 - s) (src e) p')
                      else false)
            let baseMarkNat (idx : Fin numH) (v : Fin H) (j p : ℕ) : Bool :=
              baseMarkTableNat idx ϱ (ϱ - j) v p
            let eMinEdge (e : Fin E) : ℕ := min (eV (src e)) (eV (dst e))
            let sumWEdge (e : Fin E) : ℕ :=
              ∑ x : Fin (2 ^ μ), if isActEdge e then width e (natToBits x.1) else 0
            let numCap (e : Fin E) : ℕ :=
              sumWEdge e * K_1 + 2 ^ (μ - eMinEdge e) * F * B
            let denCap (e : Fin E) : ℕ :=
              2 ^ (μ - eMinEdge e) * K_1
            let contactLoadNat (idx : Fin numH) (e : Fin E) (c : ℕ) : ℕ :=
              ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) => θVal idx x.1 >>> eMinEdge e = c),
                if isActEdge e then width e (natToBits x.1) else 0
            let contactOverNat (idx : Fin numH) (e : Fin E) (c : ℕ) : Bool :=
              decide (contactLoadNat idx e c * denCap e > numCap e)
            let isBadNat (idx : Fin numH) (v : Fin H) (p : ℕ) : Bool :=
              baseMarkNat idx v (jV v) p ||
              (!isFrozen v &&
                (List.finRange Δ).any fun aIdx =>
                  Option.elim (actInc v aIdx) false fun pr =>
                    let e := pr.1; let isDst := pr.2
                    let d := eV v - eMinEdge e
                    let τc := θVal idx (bitsToNat (shift e)) >>> eMinEdge e
                    (List.range (2 ^ d)).any fun subC =>
                      let c := if isDst then ((p <<< d) ^^^ subC) ^^^ τc else (p <<< d) ^^^ subC
                      contactOverNat idx e c)
            let badLoadNat (idx : Fin numH) : ℕ :=
              ∑ v : Fin H, ∑ p : Fin (2 ^ (μ - eV v)),
                if isBadNat idx v p.1 then subLoadNat idx v (jV v) p.1 else 0
            let originPos (v' : Fin (c_H_res * r * H)) : Fin H :=
              ⟨v'.1 / (c_H_res * r), Nat.div_lt_of_lt_mul v'.2⟩
            let isFrozen_out (v' : Fin (c_H_res * r * H)) : Bool := isFrozen (originPos v')
            let adj1 (u v : Fin H) : Prop :=
              u = v ∨ ∃ e : Fin E, (src e = u ∧ dst e = v) ∨ (dst e = u ∧ src e = v)
            let FrozenOcc := { vx : Fin H × (Fin μ → Bool) // isFrozen vx.1 = true }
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
            ∃ (D_full_out : ℕ)
              (E_out : Fin numH → ℕ)
              (src_out dst_out : ∀ (idx : Fin numH), Fin (E_out idx) → Fin (c_H_res * r * H))
              (shift_out : ∀ (idx : Fin numH), Fin (E_out idx) → (Fin μ_out → Bool))
              (width_out : ∀ (idx : Fin numH), Fin (E_out idx) → (Fin μ_out → Bool) → ℕ)
              (frozenPos_out : Fin numH → FrozenOcc → Fin (c_H_res * r * H) × (Fin μ_out → Bool))
              (cellOfIn : Fin numH → Fin H → (Fin μ → Bool) → Fin (c_H_res * r * H) × (Fin μ_out → Bool))
              (cellNumIn : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellInList : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIn idx v' x') → Fin H × (Fin μ → Bool))
              (cellNumAux : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAuxType : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAux idx v' x') → Fin numAuxTypes)
              (cellNumIntBundles : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellIntBundleWidth : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumIntBundles idx v' x') → ℕ)
              (numAtomOuter : Fin numH → ℕ)
              (atomWidth : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → ℕ)
              (atomSrc atomDst : ∀ (idx : Fin numH), Fin (numAtomOuter idx) →
                Fin (c_H_res * r * H) × (Fin μ_out → Bool))
              (atomHostEdge : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → Fin (E_out idx))
              (atomEdgeOff : ∀ (idx : Fin numH), Fin (numAtomOuter idx) → ℕ)
              (cellNumAtt : Fin numH → Fin (c_H_res * r * H) → (Fin μ_out → Bool) → ℕ)
              (cellAtt : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                Fin (cellNumAtt idx v' x') → Fin 7 → ℕ),
              let isActEdge_out (idx : Fin numH) (e' : Fin (E_out idx)) : Bool :=
                !isFrozen_out (src_out idx e') && !isFrozen_out (dst_out idx e')
              let outWidth_out (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => src_out idx e' = v'), width_out idx e' x'
              let inWidth_out (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => dst_out idx e' = v'),
                  width_out idx e' (xorVec x' (shift_out idx e'))
              let X_out (idx : Fin numH) : ℕ :=
                ∑ e' ∈ Finset.univ.filter (fun e' => isActEdge_out idx e' = true),
                  ∑ x' : Fin μ_out → Bool, width_out idx e' x'
              let OutPort (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) :=
                (Σ' (e' : Fin (E_out idx)) (_ : src_out idx e' = v'),
                  Fin (width_out idx e' x')) ⊕
                (Σ' (e' : Fin (E_out idx)) (_ : dst_out idx e' = v'),
                  Fin (width_out idx e' (xorVec x' (shift_out idx e'))))
              ∃ (inPortWireOut : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn idx v' x')) (e : Fin E),
                  src e = (cellInList idx v' x' q).1 →
                  Fin (width e (cellInList idx v' x' q).2) →
                  (Σ ib : Fin (cellNumIntBundles idx v' x'),
                    Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
                (inPortWireIn : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (q : Fin (cellNumIn idx v' x')) (e : Fin E),
                  dst e = (cellInList idx v' x' q).1 →
                  Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e))) →
                  (Σ ib : Fin (cellNumIntBundles idx v' x'),
                    Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
                (auxPortWire : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (a : Fin (cellNumAux idx v' x')),
                  Fin (auxArity u (cellAuxType idx v' x' a)) →
                  (Σ ib : Fin (cellNumIntBundles idx v' x'),
                    Fin (cellIntBundleWidth idx v' x' ib)) ⊕ OutPort idx v' x')
                (tetherOut : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out idx vx = (v', x') →
                  (e : Fin E) → src e = vx.1.1 → Fin (width e vx.1.2) →
                  OutPort idx v' x')
                (tetherIn : ∀ (idx : Fin numH) (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool)
                  (vx : FrozenOcc), frozenPos_out idx vx = (v', x') →
                  (e : Fin E) → dst e = vx.1.1 → Fin (width e (xorVec vx.1.2 (shift e))) →
                  OutPort idx v' x')
                (tetherOutSlice : ∀ (idx : Fin numH) (vx : FrozenOcc) (e : Fin E),
                  src e = vx.1.1 → Fin (E_out idx) × ℕ)
                (tetherInSlice : ∀ (idx : Fin numH) (vx : FrozenOcc) (e : Fin E),
                  dst e = vx.1.1 → Fin (E_out idx) × ℕ),
                -- (0) Parameter-space and degree-log bounds
                1 ≤ numH ∧ numH ≤ 16 * (μ * μ) * (r * r) ∧
                Nat.log 2 (2 * D_full_out) ≤ 270 * Nat.log 2 (2 * D_full) ∧
                -- (1) Uniform per-`idx` host-graph, atomic-wire, frozen, and active cell bounds
                (∀ (idx : Fin numH),
                  -- Host graph: no frozen-frozen edges, active deg ≤ 3, full deg ≤ D_full_out, locality ≤ 1
                  (∀ (e' : Fin (E_out idx)), ¬(isFrozen_out (src_out idx e') = true ∧ isFrozen_out (dst_out idx e') = true)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)), isFrozen_out v' = false →
                    (Finset.univ.filter (fun e' => isActEdge_out idx e' = true ∧ src_out idx e' = v')).card +
                    (Finset.univ.filter (fun e' => isActEdge_out idx e' = true ∧ dst_out idx e' = v')).card ≤ 3) ∧
                  (∀ (v' : Fin (c_H_res * r * H)),
                    (Finset.univ.filter (fun e' => src_out idx e' = v')).card +
                    (Finset.univ.filter (fun e' => dst_out idx e' = v')).card ≤ D_full_out) ∧
                  (∀ (e' : Fin (E_out idx)), adj1 (originPos (src_out idx e')) (originPos (dst_out idx e'))) ∧
                  -- Unit preservation & zero-or-`≥ u` guard
                  (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool), isActEdge_out idx e' = true → u ∣ width_out idx e' x') ∧
                  ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                    (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool), width_out idx e' x' = 0 ∨ u ≤ width_out idx e' x') ∧
                    numAtomOuter idx ≤ c_B_res * c_H_res * (B / u) * H * 2 ^ μ) ∧
                  -- Atomic outer wire consistency with host edges & fanout `≤ 2`
                  (∀ ao : Fin (numAtomOuter idx),
                    0 < atomWidth idx ao ∧
                    atomSrc idx ao ≠ atomDst idx ao ∧
                    (atomSrc idx ao).1 = src_out idx (atomHostEdge idx ao) ∧
                    (atomDst idx ao).1 = dst_out idx (atomHostEdge idx ao) ∧
                    (atomDst idx ao).2 =
                      xorVec (atomSrc idx ao).2 (shift_out idx (atomHostEdge idx ao)) ∧
                    atomEdgeOff idx ao + atomWidth idx ao ≤
                      width_out idx (atomHostEdge idx ao) (atomSrc idx ao).2) ∧
                  (∀ (e' : Fin (E_out idx)) (x' : Fin μ_out → Bool),
                    width_out idx e' x' =
                      ∑ ao ∈ Finset.univ.filter (fun ao : Fin (numAtomOuter idx) =>
                          atomHostEdge idx ao = e' ∧ (atomSrc idx ao).2 = x'),
                        atomWidth idx ao) ∧
                  (∀ ao : Fin (numAtomOuter idx),
                    (Finset.univ.filter fun c : Σ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool),
                        Fin (cellNumAtt idx v' x') =>
                      cellAtt idx c.1 c.2.1 c.2.2 5 = 1 ∧
                      cellAtt idx c.1 c.2.1 c.2.2 6 = ao.1).card ≤ 2) ∧
                  -- Frozen preservation, contiguous tether slices, and load bounds
                  (∀ vx : FrozenOcc,
                    originPos (frozenPos_out idx vx).1 = vx.1.1 ∧
                    (frozenPos_out idx vx).2 = natToBits (θVal idx (bitsToNat vx.1.2) >>> ϱ)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool), isFrozen_out v' = true →
                    let grp := Finset.univ.filter (fun vx : FrozenOcc =>
                      frozenPos_out idx vx = (v', x'))
                    (∑ vx ∈ grp, loadNat vx.1.1 vx.1.2) ≤ 2 * F * S_scale * B ∧
                    outWidth_out idx v' x' + inWidth_out idx v' x' ≤
                      ∑ vx ∈ grp,
                        ((∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ src e = vx.1.1),
                          width e vx.1.2) +
                        (∑ e ∈ Finset.univ.filter (fun e => isTether e = true ∧ dst e = vx.1.1),
                          width e (xorVec vx.1.2 (shift e))))) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) (vx : FrozenOcc)
                     (hvx : frozenPos_out idx vx = (v', x'))
                     (e : Fin E) (he : src e = vx.1.1) (bit : Fin (width e vx.1.2)),
                    let sl := tetherOutSlice idx vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherOut idx v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool) (vx : FrozenOcc)
                     (hvx : frozenPos_out idx vx = (v', x'))
                     (e : Fin E) (he : dst e = vx.1.1) (bit : Fin (width e (xorVec vx.1.2 (shift e)))),
                    let sl := tetherInSlice idx vx e he
                    Sum.casesOn (motive := fun _ => Prop) (tetherIn idx v' x' vx hvx e he bit)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)
                      (fun p => p.1 = sl.1 ∧ p.2.2.1 = sl.2 + bit.1)) ∧
                  -- Active partition, load, aux-arity, internal-bundle, and attachment bounds
                  (∀ (v₀ : Fin H) (x₀ : Fin μ → Bool), isFrozen v₀ = false →
                    isFrozen_out (cellOfIn idx v₀ x₀).1 = false ∧
                    ∃! q : Fin (cellNumIn idx (cellOfIn idx v₀ x₀).1 (cellOfIn idx v₀ x₀).2),
                      cellInList idx (cellOfIn idx v₀ x₀).1 (cellOfIn idx v₀ x₀).2 q = (v₀, x₀)) ∧
                  (∀ (v' : Fin (c_H_res * r * H)) (x' : Fin μ_out → Bool), isFrozen_out v' = false →
                    outWidth_out idx v' x' + inWidth_out idx v' x' ≤ c_B_res * B ∧
                    (∑ q : Fin (cellNumIn idx v' x'),
                      loadNat (cellInList idx v' x' q).1 (cellInList idx v' x' q).2) ≤
                      3 * F * S_scale * B ∧
                    (∑ a : Fin (cellNumAux idx v' x'),
                      auxArity u (cellAuxType idx v' x' a)) ≤ c_B_res * B ∧
                    (∑ ib : Fin (cellNumIntBundles idx v' x'),
                      cellIntBundleWidth idx v' x' ib) ≤ c_B_res * B ∧
                    cellNumAux idx v' x' ≤ c_B_res * (B / u) ∧
                    cellNumIntBundles idx v' x' ≤ c_B_res * (B / u) ∧
                    ((∀ e x, width e x = 0 ∨ u ≤ width e x) →
                      cellNumIn idx v' x' ≤ c_B_res * (B / u) ∧
                      cellNumAtt idx v' x' ≤ c_B_res * (B / u)) ∧
                    (∀ q : Fin (cellNumIn idx v' x'),
                      let vx := cellInList idx v' x' q
                      isFrozen vx.1 = false ∧
                      cellOfIn idx vx.1 vx.2 = (v', x') ∧
                      originPos v' = vx.1 ∧
                      x' = natToBits (θVal idx (bitsToNat vx.2) >>> ϱ)) ∧
                    (∀ ib : Fin (cellNumIntBundles idx v' x'),
                      (Finset.univ.filter fun j : Fin (cellNumAtt idx v' x') =>
                        cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = ib.1).card ≤ 2) ∧
                    -- Attachment field bounds, soundness, and uniqueness
                    (∀ j : Fin (cellNumAtt idx v' x'),
                      cellAtt idx v' x' j 0 ≤ 1 ∧
                      (cellAtt idx v' x' j 0 = 0 →
                        cellAtt idx v' x' j 1 < cellNumIn idx v' x' ∧
                        cellAtt idx v' x' j 2 < E ∧ cellAtt idx v' x' j 3 ≤ 1) ∧
                      (cellAtt idx v' x' j 0 = 1 →
                        cellAtt idx v' x' j 1 < cellNumAux idx v' x') ∧
                      cellAtt idx v' x' j 4 ≤ 3 * B ∧
                      cellAtt idx v' x' j 5 ≤ 1 ∧
                      (cellAtt idx v' x' j 5 = 0 →
                        cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x') ∧
                      (cellAtt idx v' x' j 5 = 1 →
                        cellAtt idx v' x' j 6 < numAtomOuter idx)) ∧
                    (∀ (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : src e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (cellInList idx v' x' q).2)),
                      ∃ j : Fin (cellNumAtt idx v' x'),
                        cellAtt idx v' x' j 0 = 0 ∧ cellAtt idx v' x' j 1 = q.1 ∧
                        cellAtt idx v' x' j 2 = e.1 ∧ cellAtt idx v' x' j 3 = 0 ∧
                        cellAtt idx v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                          (fun p =>
                            cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                              cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt idx v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1)
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
                    (∀ (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : dst e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e)))),
                      ∃ j : Fin (cellNumAtt idx v' x'),
                        cellAtt idx v' x' j 0 = 0 ∧ cellAtt idx v' x' j 1 = q.1 ∧
                        cellAtt idx v' x' j 2 = e.1 ∧ cellAtt idx v' x' j 3 = 1 ∧
                        cellAtt idx v' x' j 4 ≤ bit.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                          (fun p =>
                            cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = p.1.1 ∧
                            bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                              cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                              bit.1 = cellAtt idx v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1)
                                (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
                    (∀ (a : Fin (cellNumAux idx v' x'))
                       (p : Fin (auxArity u (cellAuxType idx v' x' a))),
                      ∃ j : Fin (cellNumAtt idx v' x'),
                        cellAtt idx v' x' j 0 = 1 ∧ cellAtt idx v' x' j 1 = a.1 ∧
                        cellAtt idx v' x' j 4 ≤ p.1 ∧
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                          (fun q =>
                            cellAtt idx v' x' j 5 = 0 ∧ cellAtt idx v' x' j 6 = q.1.1 ∧
                            p.1 = cellAtt idx v' x' j 4 + q.2.1)
                          (fun op =>
                            ∃ (ao : Fin (numAtomOuter idx)) (off : Fin (atomWidth idx ao)),
                              cellAtt idx v' x' j 5 = 1 ∧ cellAtt idx v' x' j 6 = ao.1 ∧
                              p.1 = cellAtt idx v' x' j 4 + off.1 ∧
                              Sum.casesOn (motive := fun _ => Prop) op
                                (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + off.1)
                                (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + off.1))) ∧
                    -- Attachment uniqueness (interval uniquely determines target wire)
                    (∀ (j : Fin (cellNumAtt idx v' x')) (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : src e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (cellInList idx v' x' q).2)),
                      cellAtt idx v' x' j 0 = 0 → cellAtt idx v' x' j 1 = q.1 →
                      cellAtt idx v' x' j 2 = e.1 → cellAtt idx v' x' j 3 = 0 →
                      cellAtt idx v' x' j 4 ≤ bit.1 →
                      (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                         (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                        bit.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                          (fun p => p.1.1 = cellAtt idx v' x' j 6 ∧ bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun _ => False)) ∧
                      (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                         (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                        bit.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireOut idx v' x' q e he bit)
                          (fun _ => False)
                          (fun op =>
                            let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                            Sum.casesOn (motive := fun _ => Prop) op
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))))) ∧
                    (∀ (j : Fin (cellNumAtt idx v' x')) (q : Fin (cellNumIn idx v' x')) (e : Fin E)
                       (he : dst e = (cellInList idx v' x' q).1)
                       (bit : Fin (width e (xorVec (cellInList idx v' x' q).2 (shift e)))),
                      cellAtt idx v' x' j 0 = 0 → cellAtt idx v' x' j 1 = q.1 →
                      cellAtt idx v' x' j 2 = e.1 → cellAtt idx v' x' j 3 = 1 →
                      cellAtt idx v' x' j 4 ≤ bit.1 →
                      (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                         (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                        bit.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                          (fun p => p.1.1 = cellAtt idx v' x' j 6 ∧ bit.1 = cellAtt idx v' x' j 4 + p.2.1)
                          (fun _ => False)) ∧
                      (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                         (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                        bit.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (inPortWireIn idx v' x' q e he bit)
                          (fun _ => False)
                          (fun op =>
                            let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                            Sum.casesOn (motive := fun _ => Prop) op
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))
                              (fun p => p.1 = atomHostEdge idx ao ∧ p.2.2.1 = atomEdgeOff idx ao + (bit.1 - cellAtt idx v' x' j 4))))) ∧
                    (∀ (j : Fin (cellNumAtt idx v' x')) (a : Fin (cellNumAux idx v' x'))
                       (p : Fin (auxArity u (cellAuxType idx v' x' a))),
                      cellAtt idx v' x' j 0 = 1 → cellAtt idx v' x' j 1 = a.1 →
                      cellAtt idx v' x' j 4 ≤ p.1 →
                      (∀ (_h0 : cellAtt idx v' x' j 5 = 0)
                         (hlt : cellAtt idx v' x' j 6 < cellNumIntBundles idx v' x'),
                        p.1 < cellAtt idx v' x' j 4 + cellIntBundleWidth idx v' x' ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                          (fun q => q.1.1 = cellAtt idx v' x' j 6 ∧ p.1 = cellAtt idx v' x' j 4 + q.2.1)
                          (fun _ => False)) ∧
                      (∀ (_h1 : cellAtt idx v' x' j 5 = 1)
                         (hlt : cellAtt idx v' x' j 6 < numAtomOuter idx),
                        p.1 < cellAtt idx v' x' j 4 + atomWidth idx ⟨cellAtt idx v' x' j 6, hlt⟩ →
                        Sum.casesOn (motive := fun _ => Prop) (auxPortWire idx v' x' a p)
                          (fun _ => False)
                          (fun op =>
                            let ao : Fin (numAtomOuter idx) := ⟨cellAtt idx v' x' j 6, hlt⟩
                            Sum.casesOn (motive := fun _ => Prop) op
                              (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + (p.1 - cellAtt idx v' x' j 4))
                              (fun q => q.1 = atomHostEdge idx ao ∧ q.2.2.1 = atomEdgeOff idx ao + (p.1 - cellAtt idx v' x' j 4))))))) ∧
                -- (2) Exact value preservation for EVERY `(K, ι, extDeg, table, idx, ext)`
                (∀ (K : Type) [Field K] (ι : k →+* K)
                  (extDeg : Fin H → (Fin μ → Bool) → ℕ)
                  (_hext : ∀ v x, isFrozen v = false → extDeg v x = 0)
                  (table : ∀ (v : Fin H) (x : Fin μ → Bool),
                    (Fin (extDeg v x) → Bool) →
                    ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
                    ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
                  (idx : Fin numH) (ext : ∀ v x, Fin (extDeg v x) → Bool),
                  (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
                    ∏ v : Fin H, ∏ x : Fin μ → Bool,
                      table v x (ext v x)
                        (fun e _ bit => assign e x bit)
                        (fun e _ bit => assign e (xorVec x (shift e)) bit)) =
                  ∑ assign' : (e' : Fin (E_out idx)) → (x' : Fin μ_out → Bool) →
                      Fin (width_out idx e' x') → Bool,
                    ∏ v' : Fin (c_H_res * r * H), ∏ x' : Fin μ_out → Bool,
                      if isFrozen_out v' then
                        ∏ vx ∈ (Finset.univ.filter (fun vx : FrozenOcc =>
                            frozenPos_out idx vx = (v', x'))).attach,
                          table vx.1.1.1 vx.1.1.2 (ext vx.1.1.1 vx.1.1.2)
                            (fun e he bit =>
                              Sum.casesOn (motive := fun _ => Bool) (tetherOut idx v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                (fun p => assign' p.1 x' p.2.2)
                                (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2))
                            (fun e he bit =>
                              Sum.casesOn (motive := fun _ => Bool) (tetherIn idx v' x' vx.1 (Finset.mem_filter.mp vx.2).2 e he bit)
                                (fun p => assign' p.1 x' p.2.2)
                                (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2))
                      else
                        ∑ intA : (ib : Fin (cellNumIntBundles idx v' x')) →
                            Fin (cellIntBundleWidth idx v' x' ib) → Bool,
                          (∏ q : Fin (cellNumIn idx v' x'),
                            let vx := cellInList idx v' x' q
                            table vx.1 vx.2 (fun _ => false)
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (inPortWireOut idx v' x' q e he bit)
                                  (fun p => intA p.1 p.2)
                                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                    (fun p => assign' p.1 x' p.2.2)
                                    (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2)))
                              (fun e he bit =>
                                Sum.casesOn (motive := fun _ => Bool) (inPortWireIn idx v' x' q e he bit)
                                  (fun p => intA p.1 p.2)
                                  (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                    (fun p => assign' p.1 x' p.2.2)
                                    (fun p => assign' p.1 (xorVec x' (shift_out idx p.1)) p.2.2)))) *
                          (∏ a : Fin (cellNumAux idx v' x'),
                            ι (auxTab u (cellAuxType idx v' x' a) fun p =>
                              Sum.casesOn (motive := fun _ => Bool) (auxPortWire idx v' x' a p)
                                (fun q => intA q.1 q.2)
                                (fun op => Sum.casesOn (motive := fun _ => Bool) op
                                  (fun q => assign' q.1 x' q.2.2)
                                  (fun q => assign' q.1 (xorVec x' (shift_out idx q.1)) q.2.2))))) ∧
                -- (3) Deterministic per-`idx` wire-width bound & expected wire-width bound
                (∀ idx : Fin numH,
                  (X_out idx : ℝ) ≤
                    (44 * C_rot * (y : ℝ) ^ ζ + 88 * ((h_row + 2 : ℕ) : ℝ) + 1) * (M_real + σ) +
                    (W_det : ℝ) * ((badLoadNat idx : ℝ) / (S_scale : ℝ))) ∧
                ((∑ idx : Fin numH, (X_out idx : ℝ)) / (numH : ℝ) ≤
                  200 * (1 + C_rot * (y : ℝ) ^ ζ + (h_row : ℝ)) * (M_real + σ)) := by
  sorry

end SimpleOmega94
