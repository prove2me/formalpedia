-- Prove2me | Theorems.hex_47.hex_b3.Thm_SimpleOmega94_compression_colony_pack
-- name    : SimpleOmega94.compression_colony_pack
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:10:30.195179+00:00
-- url     : https://prove2.me/theorems/47b359a5-bdf9-50c4-819c-c554e6752a6d
-- title:
--   Dyadic Colony Grouping, Anchor Detachment, Greedy Bin-Packing, and Canonical Bundling
-- statement:
--   Let $K$ be a field, $g_0, D \ge 1$, and set $g_1 := g_0 + 1$ and $g_{\mathrm{col}} := g_1 \cdot 2^{64 \lceil \log_2(2 g_1) \rceil} + g_1$. Consider a masked network on $H$ host positions, $2^\mu$ blocks ($1 \le \varrho \le \mu$), slot counts $\mathrm{numSlots}(h) \ge 1$, external wires into $\mathrm{Fin}\,n_{\mathrm{ext}}$, and edges routed along an underlying loopless host multigraph of max degree $\le g_0$. Assume that connected occurrences (`intDeg > 0`) obey minimum nonzero internal degree $u_{\min} \in [1, T]$, per-host-block total load $\le D T$, per-slot external degree $\le T / 2$, total connected degree $\le L$, squared connected degree $\le L T$, $48 D n_{\mathrm{ext}} \le L$, and $4 H 2^{\mu - \varrho} D T \le L$.
--
--   Detaching external wires onto mirror anchor positions in $\mathrm{Fin}(2H)$ and applying the explicit $\mathbb{F}_{2^\varrho}^\times$-linear permutation family `alphaPerm ϱ α` together with the dyadic colony marking rule `colMark` at threshold $24 D T$, set $W := 36 L$ and $M_{\mathrm{bin}} := \lfloor T / u_{\min} \rfloor + 1$. Then:
--
--   1. **Existence of a good shift multiplier:** There exists $\alpha \in \mathrm{Fin}(2^\varrho - 1)$ whose total marked dyadic colony count satisfies
--      $$
--      \mathrm{totalMarked}(\alpha) \;\le\; \left\lfloor \frac{L}{D T} \right\rfloor.
--      $$
--   2. **Colony host graph, greedy bin-packing, and canonical bundling for every good $\alpha$:** For every $\alpha$ satisfying $\mathrm{totalMarked}(\alpha) \le \lfloor L / (D T) \rfloor$, there exists a loopless undirected colony host graph $(\mathrm{numHost}, \mathrm{adj})$ with $\mathrm{numHost} \le \lfloor W / (D T) \rfloor$, max degree $\le g_{\mathrm{col}}$, and an explicit embedding `hostColKey` indexing the active dyadic colonies `(v, g, colDep, colPref)` such that for every proper distance-$2$ coloring `col` of `adj`, there is a canonically bundled `TensorNet K nExt` satisfying **all** structural and energy hypotheses of `SimpleOmega94.local_arity_concentration`:
--      - at most $100 D$ vertices and total degree $\le 100 D T$ per host cell;
--      - squared-degree energy $\sum_v (\deg v)^2 \le W T$;
--      - anchor vertices carrying pure identity tables `relayIdTab K (outExtDeg v)` with $\mathrm{outExtDeg}\,v \le 12 T$;
--      - non-anchor vertices formed by greedily bin-packing connected occurrences inside each colony into bins of at most $M_{\mathrm{bin}}$ members;
--      - canonical `(col, locIdx, j)` lexicographic port ordering and exact evaluation preservation (up to the product over disconnected `intDeg = 0` occurrences).
--
--   This theorem provides the explicit bridge between the masked halving-pass representations and `local_arity_concentration` (Lemma 7.5) inside the proof of Proposition 7.6 / Theorem 7.1 (`network_compression`).

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Explicit dyadic colony grouping, anchor detachment, greedy bin-packing, and canonical
bundling (`compression_colony_pack`):**
Given any masked network on `2^μ` blocks over an explicit host-edge multigraph of max degree
`≤ g_0` satisfying load, squared-arity, and minimum-nonzero-arity bounds on connected vertices,
detaches external bits onto pure `relayIdTab` anchors in `Fin (2 * H)`, shows existence of a
good `α : Fin (2 ^ ϱ - 1)` with explicit `totalMarked α ≤ L / (D * T)` via
`halving_colonies_and_bases` Part (3), and for EVERY such good `α` builds the exact colony host
graph `(numHost, adj)` of max degree `≤ g_col` with explicit colony keys `hostColKey`, greedily
bin-packs connected non-anchor occurrences into bins of `≤ T / u_min + 1` members, merges each
anchor colony into a single `relayIdTab` anchor of arity `≤ 24 * T`, and for any 2-distance
proper coloring `col` of `adj` outputs a canonically bundled `TensorNet` satisfying every input
hypothesis of `local_arity_concentration` (with `W := 36 * L`), exact evaluation preservation,
and explicit bin-table composition. -/
theorem compression_colony_pack :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let relayIdTab (K : Type) [Field K] (w : ℕ) : (Fin (2 * w) → Bool) → K := fun y =>
      if ∀ j : Fin w,
          y ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left w Nat.zero_lt_two)⟩ =
          y ⟨w + j.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 w) (Nat.two_mul w).symm⟩
      then 1 else 0
    -- Explicit `alphaPerm` and dyadic colony marking matching `halving_mixing` & `halving_colonies_and_bases`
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
      match (List.range (2 ^ d)).find? (fun c => isIrredPolyBits d (2 ^ d + c)) with
      | some c => 2 ^ d + c
      | none => 0
    let alphaPerm (ϱ : ℕ) (α : Fin (2 ^ ϱ - 1)) (i : Fin (2 ^ ϱ)) : Fin (2 ^ ϱ) :=
      ⟨polyMulModBits (irredPoly ϱ) (α.1 + 1) i.1 % 2 ^ ϱ, Nat.mod_lt _ (Nat.two_pow_pos ϱ)⟩
    let colIntervalLoad (H μ_hi ϱ : ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ ϱ) => (αPerm i).1 >>> (ϱ - j) = p),
        load v g i
    let colMarkTable (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) : ℕ → ℕ → Fin H → Fin (2 ^ μ_hi) → ℕ → Bool :=
      Nat.rec
        (fun _ v g p => decide (colIntervalLoad H μ_hi ϱ αPerm load v g ϱ p > thresh))
        (fun rem prev r' v g p =>
          if r' ≤ rem then prev r' v g p
          else
            let j := ϱ - (rem + 1)
            decide (colIntervalLoad H μ_hi ϱ αPerm load v g j p > thresh) ||
            prev rem v g (2 * p) || prev rem v g (2 * p + 1) ||
            (List.finRange E).any fun e =>
              let s := stepOf e
              if 1 ≤ s ∧ s ≤ rem + 1 then
                let g' : Fin (2 ^ μ_hi) :=
                  ⟨g.1 ^^^ (shiftHi e).1, Nat.xor_lt_two_pow g.2 (shiftHi e).2⟩
                let τs := (αPerm (shiftLo e)).1 >>> (ϱ - (j + s))
                (List.range (2 ^ s)).any fun q =>
                  let p' := ((p <<< s) ^^^ q) ^^^ τs
                  (decide (src e = v) && prev (rem + 1 - s) (dst e) g' p') ||
                  (decide (dst e = v) && prev (rem + 1 - s) (src e) g' p')
              else false)
    let colMark (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (j p : ℕ) : Bool :=
      colMarkTable H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh ϱ (ϱ - j) v g p
    let colDepth (H E μ_hi ϱ : ℕ)
        (src dst : Fin E → Fin H)
        (shiftHi : Fin E → Fin (2 ^ μ_hi))
        (shiftLo : Fin E → Fin (2 ^ ϱ))
        (stepOf : Fin E → ℕ)
        (αPerm : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (load : Fin H → Fin (2 ^ μ_hi) → Fin (2 ^ ϱ) → ℝ)
        (thresh : ℝ) (v : Fin H) (g : Fin (2 ^ μ_hi)) (i : Fin (2 ^ ϱ)) : ℕ :=
      ((List.range (ϱ + 1)).find? fun j =>
        !colMark H E μ_hi ϱ src dst shiftHi shiftLo stepOf αPerm load thresh v g j
          ((αPerm i).1 >>> (ϱ - j))).getD ϱ
    ∀ (K : Type) [Field K] (g_0 D : ℕ),
      1 ≤ g_0 → 1 ≤ D →
      let g_1 : ℕ := g_0 + 1
      let g_col : ℕ := g_1 * 2 ^ (64 * Nat.clog 2 (2 * g_1)) + g_1
      ∀ (H E_host E μ ϱ nExt L T u_min : ℕ)
        (_hϱ1 : 1 ≤ ϱ) (hϱμ : ϱ ≤ μ) (_hL : 1 ≤ L) (_hT : 1 ≤ T)
        (_hu1 : 1 ≤ u_min) (_huT : u_min ≤ T)
        (srcH dstH : Fin E_host → Fin H)
        (shiftH : Fin E_host → (Fin μ → Bool))
        (_hNoLoopH : ∀ eh, srcH eh ≠ dstH eh)
        (_hDegH : ∀ h : Fin H,
          (Finset.univ.filter fun eh => srcH eh = h).card +
          (Finset.univ.filter fun eh => dstH eh = h).card ≤ g_0)
        (numSlots : Fin H → ℕ)
        (_hSlotsPos : ∀ h, 1 ≤ numSlots h)
        (extDeg : ∀ h : Fin H, Fin (numSlots h) → (Fin μ → Bool) → ℕ)
        (extWire : ∀ h s x, Fin (extDeg h s x) → Fin nExt)
        (_hExtInj : ∀ h₁ s₁ x₁ p₁ h₂ s₂ x₂ p₂,
          extWire h₁ s₁ x₁ p₁ = extWire h₂ s₂ x₂ p₂ →
          (⟨h₁, s₁, x₁, p₁⟩ :
            Σ (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool), Fin (extDeg h s x)) =
          ⟨h₂, s₂, x₂, p₂⟩)
        (_hExtSingle : ∀ h s x, 0 < extDeg h s x → numSlots h = 1)
        (src dst : Fin E → Σ h : Fin H, Fin (numSlots h))
        (shift : Fin E → (Fin μ → Bool))
        (width : Fin E → (Fin μ → Bool) → ℕ),
        let intDeg (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => src e = ⟨h, s⟩), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => dst e = ⟨h, s⟩), width e (xorVec x (shift e)))
        let fullDeg (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
          extDeg h s x + intDeg h s x
        (∀ e, ∃ eh : Fin E_host,
          (((src e).1 = srcH eh ∧ (dst e).1 = dstH eh) ∨
           ((src e).1 = dstH eh ∧ (dst e).1 = srcH eh)) ∧
          shift e = shiftH eh) →
        (∀ h s x, intDeg h s x = 0 ∨ u_min ≤ intDeg h s x) →
        (∀ h x, (∑ s : Fin (numSlots h), fullDeg h s x) ≤ D * T) →
        (∀ h s x, 2 * extDeg h s x ≤ T) →
        (∑ h : Fin H, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool,
          if 0 < intDeg h s x then fullDeg h s x else 0) ≤ L →
        (∑ h : Fin H, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool,
          if 0 < intDeg h s x then (fullDeg h s x) ^ 2 else 0) ≤ L * T →
        48 * D * nExt ≤ L →
        4 * H * 2 ^ (μ - ϱ) * D * T ≤ L →
        let hiBits (x : Fin μ → Bool) : Fin (2 ^ (μ - ϱ)) :=
          ⟨bitsToNat (fun k : Fin (μ - ϱ) => x ⟨ϱ + k.1, by omega⟩), bitsToNat_lt _⟩
        let loBits (x : Fin μ → Bool) : Fin (2 ^ ϱ) :=
          ⟨bitsToNat (fun k : Fin ϱ => x ⟨k.1, by omega⟩), bitsToNat_lt _⟩
        let combineBits (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : Fin μ → Bool :=
          fun k => if _hk : k.1 < ϱ then Nat.testBit i.1 k.1 else Nat.testBit g.1 (k.1 - ϱ)
        let srcExt (e : Fin (E_host + H)) : Fin (2 * H) :=
          if he : e.1 < E_host then ⟨(srcH ⟨e.1, he⟩).1, by omega⟩
          else ⟨e.1 - E_host, by omega⟩
        let dstExt (e : Fin (E_host + H)) : Fin (2 * H) :=
          if he : e.1 < E_host then ⟨(dstH ⟨e.1, he⟩).1, by omega⟩
          else ⟨H + (e.1 - E_host), by omega⟩
        let shiftExtHi (e : Fin (E_host + H)) : Fin (2 ^ (μ - ϱ)) :=
          if he : e.1 < E_host then hiBits (shiftH ⟨e.1, he⟩) else ⟨0, Nat.two_pow_pos _⟩
        let shiftExtLo (e : Fin (E_host + H)) : Fin (2 ^ ϱ) :=
          if he : e.1 < E_host then loBits (shiftH ⟨e.1, he⟩) else ⟨0, Nat.two_pow_pos _⟩
        let stepExt (_ : Fin (E_host + H)) : ℕ := 64 * Nat.clog 2 (2 * g_1)
        let loadExt (v : Fin (2 * H)) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℝ :=
          let bx := combineBits g i
          if hv : v.1 < H then
            ((∑ s : Fin (numSlots ⟨v.1, hv⟩),
              if 0 < intDeg ⟨v.1, hv⟩ s bx then fullDeg ⟨v.1, hv⟩ s bx else 0 : ℕ) : ℝ)
          else
            ((D * ∑ s : Fin (numSlots ⟨v.1 - H, by omega⟩),
              if 0 < intDeg ⟨v.1 - H, by omega⟩ s bx then
                2 * extDeg ⟨v.1 - H, by omega⟩ s bx
              else 0 : ℕ) : ℝ)
        let totalMarked (α : Fin (2 ^ ϱ - 1)) : ℕ :=
          ∑ v : Fin (2 * H), ∑ g : Fin (2 ^ (μ - ϱ)), ∑ j : Fin (ϱ + 1),
            ∑ p : Fin (2 ^ j.1),
              cond (colMark (2 * H) (E_host + H) (μ - ϱ) ϱ srcExt dstExt shiftExtHi shiftExtLo
                stepExt (alphaPerm ϱ α) loadExt (24 * ((D * T : ℕ) : ℝ)) v g j.1 p.1) 1 0
        let W : ℕ := 36 * L
        let M_bin : ℕ := T / u_min + 1
        let InOcc := Σ (h : Fin H), Fin (numSlots h) × (Fin μ → Bool)
        -- (2a) Existence of a good `α`
        (∃ α : Fin (2 ^ ϱ - 1), totalMarked α ≤ L / (D * T)) ∧
        -- (2b) Deterministic colony host graph + bin packing + canonical bundling for EVERY good `α`
        ∀ (α : Fin (2 ^ ϱ - 1)), totalMarked α ≤ L / (D * T) →
          let colDep (v : Fin (2 * H)) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
            colDepth (2 * H) (E_host + H) (μ - ϱ) ϱ srcExt dstExt shiftExtHi shiftExtLo
              stepExt (alphaPerm ϱ α) loadExt (24 * ((D * T : ℕ) : ℝ)) v g i
          let colPref (v : Fin (2 * H)) (g : Fin (2 ^ (μ - ϱ))) (i : Fin (2 ^ ϱ)) : ℕ :=
            (alphaPerm ϱ α i).1 >>> (ϱ - colDep v g i)
          ∃ (numHost : ℕ) (adj : Fin numHost → Fin numHost → Bool)
            (hostColKey : Fin numHost ↪ Fin (2 * H) × Fin (2 ^ (μ - ϱ)) × ℕ × ℕ),
            let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
              Nat.rec (fun u v => u = v)
                (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
            numHost ≤ W / (D * T) ∧
            (∀ u v, adj u v = adj v u) ∧
            (∀ u, adj u u = false) ∧
            (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g_col) ∧
            -- Exact bijection between `Fin numHost` and active dyadic colonies `(v, g, j, p)`
            (∀ v g i, (v, g, colDep v g i, colPref v g i) ∈ Set.range hostColKey) ∧
            (∀ u, ∃ v g i, hostColKey u = (v, g, colDep v g i, colPref v g i)) ∧
            (∀ u₁ u₂, adj u₁ u₂ = true ↔
              u₁ ≠ u₂ ∧ ∃ (e : Fin (E_host + H)) (g₁ : Fin (2 ^ (μ - ϱ))) (i₁ : Fin (2 ^ ϱ)),
                let g₂ : Fin (2 ^ (μ - ϱ)) :=
                  ⟨g₁.1 ^^^ (shiftExtHi e).1, Nat.xor_lt_two_pow g₁.2 (shiftExtHi e).2⟩
                let i₂ : Fin (2 ^ ϱ) :=
                  ⟨i₁.1 ^^^ (shiftExtLo e).1, Nat.xor_lt_two_pow i₁.2 (shiftExtLo e).2⟩
                (hostColKey u₁ = (srcExt e, g₁, colDep (srcExt e) g₁ i₁, colPref (srcExt e) g₁ i₁) ∧
                 hostColKey u₂ = (dstExt e, g₂, colDep (dstExt e) g₂ i₂, colPref (dstExt e) g₂ i₂)) ∨
                (hostColKey u₁ = (dstExt e, g₁, colDep (dstExt e) g₁ i₁, colPref (dstExt e) g₁ i₁) ∧
                 hostColKey u₂ = (srcExt e, g₂, colDep (srcExt e) g₂ i₂, colPref (srcExt e) g₂ i₂))) ∧
            ∀ (numCols : ℕ) (col : Fin numHost → Fin numCols),
              (∀ u v, u ≠ v → walkReach 2 u v → col u ≠ col v) →
              ∃ (numVerts numIntEdges : ℕ)
                (deg : Fin numVerts → ℕ)
                (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                (hInt : ∀ e : Fin numIntEdges,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (hIntPos : ∀ e : Fin numIntEdges,
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card)
                (hExt : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hostOf : Fin numVerts → Fin numHost)
                (locIdx : Fin numVerts → Fin (100 * D))
                (isAnchor : Fin numVerts → Bool)
                (outExtDeg : Fin numVerts → ℕ)
                (inBundleW : Fin numVerts → Fin numVerts → ℕ)
                (hAncDeg : ∀ v : Fin numVerts, isAnchor v = true → deg v = 2 * outExtDeg v),
                -- All host-graph, bundling, and size hypotheses of `local_arity_concentration`
                (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) ∧
                (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) ∧
                (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) ∧
                (∀ v, isAnchor v = false → outExtDeg v = 0) ∧
                (∀ u v, inBundleW u v = inBundleW v u) ∧
                (∀ u, inBundleW u u = 0) ∧
                (∀ u v, 0 < inBundleW u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                (∀ v, deg v = outExtDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
                (∀ v (p : Fin (deg v)), p.1 < outExtDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                  ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                    pv.1 = outExtDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
                        (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
                        inBundleW v u') + j ∧
                    pu.1 = outExtDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
                        (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
                        inBundleW u v') + j ∧
                    wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
                (∀ v₁ p₁ v₂ p₂ e,
                  wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
                  hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
                (Finset.univ.image hostOf).card ≤ W / (D * T) ∧
                (∀ h : Fin numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D) ∧
                (∀ h : Fin numHost,
                  (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤ 100 * D * T) ∧
                (∑ v : Fin numVerts, (deg v) ^ 2) ≤ W * T ∧
                (∀ v : Fin numVerts, isAnchor v = true → outExtDeg v ≤ 12 * T) ∧
                -- Explicit anchor (`relayIdTab`) and bin (`≤ M_bin` members) structure + exact eval
                ∃ (binMembers : Fin numVerts → List InOcc)
                  (binOf : { o : InOcc // 0 < intDeg o.1 o.2.1 o.2.2 } ≃
                    Σ v : { v : Fin numVerts // isAnchor v = false }, Fin (binMembers v.1).length)
                  (binPortEquiv : ∀ (v : Fin numVerts), isAnchor v = false →
                    Fin (deg v) ≃
                      Σ (i : Fin (binMembers v).length),
                        let o := (binMembers v)[i]
                        Fin (extDeg o.1 o.2.1 o.2.2) ⊕
                        (Σ' (e : Fin E) (_ : src e = ⟨o.1, o.2.1⟩), Fin (width e o.2.2)) ⊕
                        (Σ' (e : Fin E) (_ : dst e = ⟨o.1, o.2.1⟩),
                          Fin (width e (xorVec o.2.2 (shift e))))),
                  (∀ v, isAnchor v = true → binMembers v = []) ∧
                  (∀ v, isAnchor v = false →
                    1 ≤ (binMembers v).length ∧ (binMembers v).length ≤ M_bin) ∧
                  (∀ o : { o : InOcc // 0 < intDeg o.1 o.2.1 o.2.2 },
                    (binMembers (binOf o).1.1)[(binOf o).2] = o.1) ∧
                  (∀ o : { o : InOcc // 0 < intDeg o.1 o.2.1 o.2.2 },
                    let hv : Fin (2 * H) := ⟨o.1.1.1, by omega⟩
                    let g := hiBits o.1.2.2
                    let i := loBits o.1.2.2
                    hostColKey (hostOf (binOf o).1.1) = (hv, g, colDep hv g i, colPref hv g i)) ∧
                  ∀ (table : ∀ (h : Fin H) (s : Fin (numSlots h)) (x : Fin μ → Bool),
                      (Fin (extDeg h s x) → Bool) →
                      ((e : Fin E) → src e = ⟨h, s⟩ → Fin (width e x) → Bool) →
                      ((e : Fin E) → dst e = ⟨h, s⟩ → Fin (width e (xorVec x (shift e))) → Bool) → K),
                    let Nout : TensorNet K nExt :=
                      { numVerts := numVerts
                        numIntEdges := numIntEdges
                        deg := deg
                        wire := wire
                        int_deg_le_two := hInt
                        ext_deg_le_one := hExt
                        table := fun v y =>
                          if ha : isAnchor v = true then
                            relayIdTab K (outExtDeg v) (fun q => y (q.cast (hAncDeg v ha).symm))
                          else
                            ∏ i : Fin (binMembers v).length,
                              let o := (binMembers v)[i]
                              let rd := fun p =>
                                y ((binPortEquiv v (Bool.eq_false_iff.mpr ha)).symm ⟨i, p⟩)
                              table o.1 o.2.1 o.2.2
                                (fun p => rd (Sum.inl p))
                                (fun e he b => rd (Sum.inr (Sum.inl ⟨e, he, b⟩)))
                                (fun e he b => rd (Sum.inr (Sum.inr ⟨e, he, b⟩))) }
                    ∀ x : Fin nExt → Bool,
                      Nout.eval x *
                        (∏ h : Fin H, ∏ s : Fin (numSlots h), ∏ bx : Fin μ → Bool,
                          if h0 : intDeg h s bx = 0 then
                            table h s bx (fun p => x (extWire h s bx p))
                              (fun e he b => False.elim (by
                                have hle : width e bx ≤ intDeg h s bx :=
                                  Nat.le_trans
                                    (Finset.single_le_sum (f := fun e' : Fin E => width e' bx)
                                      (fun _ _ => Nat.zero_le _)
                                      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                                    (Nat.le_add_right _ _)
                                have := b.2; omega))
                              (fun e he b => False.elim (by
                                have hle : width e (xorVec bx (shift e)) ≤ intDeg h s bx :=
                                  Nat.le_trans
                                    (Finset.single_le_sum
                                      (f := fun e' : Fin E => width e' (xorVec bx (shift e')))
                                      (fun _ _ => Nat.zero_le _)
                                      (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩))
                                    (Nat.le_add_left _ _)
                                have := b.2; omega))
                          else 1) =
                      ∑ assign : (e : Fin E) → (bx : Fin μ → Bool) → Fin (width e bx) → Bool,
                        ∏ h : Fin H, ∏ s : Fin (numSlots h), ∏ bx : Fin μ → Bool,
                          table h s bx (fun p => x (extWire h s bx p))
                            (fun e _ b => assign e bx b)
                            (fun e _ b => assign e (xorVec bx (shift e)) b) := by
  sorry

end SimpleOmega94
