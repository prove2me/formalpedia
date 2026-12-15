-- Prove2me | Theorems.hex_15.hex_a6.Thm_SimpleOmega94_local_conc_step10
-- name    : SimpleOmega94.local_conc_step10
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T01:07:11.958605+00:00
-- url     : https://prove2.me/theorems/15a67167-d8bc-5736-9334-9f36b128b90c
-- title:
--   Local Arity Concentration Step 10: Gauge Normalization, Extended Planting Span, and Hybrid 3-Layer Planting
-- statement:
--   This helper theorem provides the four algebraic planting and width-bound engines for the hybrid 3-layer `(A_even, A_odd, B)` cascade of Lemma 7.5 (`SimpleOmega94.local_arity_concentration`):
--
--   1. **Unoccupied-cell gauge normalization `(10a)`:** For `local_conc_step6.1`'s local cell form `locForm`, there exists a purely $1$-hop local scalar gauge `gOcc` (depending only on a cell's color, neighbor-presence mask, and neighbor-occupancy mask) such that on every distance-$2$-colored host graph of max degree $\le g$, the product of `locForm^R` over all unoccupied cells equals $\prod_{h : \mathrm{occ}(h)} \mathrm{gOcc}(h)^R$, eliminating unoccupied host cells from the contraction sum.
--
--   2. **Extended Pfaffian planting span and global seam-energy forcing `(10b)`:**
--      - Given injective sites $z : \mathrm{Fin}\,s \to K$ and disjoint auxiliary sites $\xi : \mathrm{Fin}\,\nu \to K$ ($\nu = s M_{\mathrm{gen}}$), even target energies $h_i < 2 M_{\mathrm{gen}}$ with $\sum_i \lfloor\sqrt{h_i}\rfloor \le N_{\max}$, and any local tensor $L : (\forall i, \mathrm{StrictPart}(h_i)) \to K$, there exists an explicit linear combination $\alpha$ supported on even subsets $T \subseteq \mathrm{Fin}\,\nu$ of size $\le N_{\max}$ such that the Cauchy-Pfaffian pairing recovers $L(I)$ whenever $\sum_{m \in I_i} (2m + 1) = h_i$ for all $i$ and vanishes identically on all wrong-energy configurations $I$ obeying $m < M_{\mathrm{gen}}$ and $\sum_i |I_i| \le N_{\max}$.
--      - On any host graph of max degree $\le g$ (including graphs with cycles), coupling the extended planting span across all $R$ species enforces exact global seam-energy equality:
--        $$
--        \sum_{I_{\mathrm{seam}}} \prod_{h, \mathrm{sp}} L_h(\dots) \;=\; \sum_{a : \forall e, \mathrm{StrictPartPow}\,R\,(R \cdot h_{\mathrm{seam}}(e))} \prod_{h, \mathrm{sp}} \sum_T \alpha_h(T)\,\mathrm{Pf}(\dots).
--        $$
--
--   3. **Hybrid 3-layer `(A_even, A_odd, B)` chunked cell planting `(10c)`:** Expands any planted cell across $R = M_{\mathrm{ch}} R_{\mathrm{blk}} b$ species into three coupled Cauchy-Pfaffian layers — `A_even` at $(z_P, \xi_P)$ across $R$ single species, `A_odd` at $(z_b, \xi_b)$ across $R$ single species (empty on $\mathrm{Fin}\,s_{\mathrm{cell}}$), and `B` at $\xi$ across $2 R'$ twin species — preserving exact contraction equality under chunking into $M_{\mathrm{ch}}$ species chunks.
--
--   4. **Exact natural-number width bounds `(10d)`:** Establishes the explicit arithmetic width bounds for the `A_odd` layer ($F \cdot E_{\mathrm{odd}} \le E_{\mathrm{cell,cap}}$), the crossing-parity bundle $(650000 g D^2)(R_{\mathrm{blk}} b)$, and `selW`.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_d1.hex_b9.Thm_SimpleOmega94_local_conc_step6
import Theorems.hex_8e.hex_ce.Thm_SimpleOmega94_local_conc_step8
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 10 (Unoccupied-cell gauge normalization, extended Pfaffian planting span
with global `H_seams` seam-energy forcing, hybrid `(A_even, A_odd, B)` chunked planting, and
`A_odd` / parity-vector width bounds):**
Exports the four algebraic planting bridges needed for the 3-layer `(A_even, A_odd, B)` cascade:
- **(10a)** Unoccupied-cell gauge normalization of `local_conc_step6.1`'s `locForm`: absorbs the
  product of unoccupied cells into a purely 1-hop local scalar `gOcc` on occupied cells.
- **(10b)** Extended Pfaffian planting span (`pfaffian_planting_span_ext`, vanishing on all
  `I : Fin s → Finset ℕ` with `∀ i, ∀ m ∈ I i, m < M_gen`, `∑ |I i| ≤ N_max`, and wrong energies)
  plus exact global seam-energy forcing on arbitrary degree-`≤ g` graphs (including cycles).
- **(10c)** Hybrid `(A_even` at `(z_P, ξ_P)` `R` single species, `A_odd` at `(z_b, ξ_b)` `R`
  single species with `∅` on `Fin s_cell`, `B` at `ξ` `2 R'` twin species`)` chunked cell
  planting identity for arbitrary `I_A : Fin R → Fin s_cell → Finset ℕ` and arbitrary `N_gen`.
- **(10d)** Exact `ℕ` width bounds for the `A_odd` layer (`F * E_odd ≤ E_cell_cap`), the
  crossing-parity bundle `(650000 * g * D^2) * (R_blk * b)`, and `selW`. -/
theorem local_conc_step10 :
    -- (10a) Unoccupied-cell gauge normalization for `local_conc_step6.1`'s `locForm`
    (∀ (D g numCols : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g)
        (hOfQ : ℕ → ℕ) (_hh0 : hOfQ 0 = 0)
        (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (hOfQ q)),
      let s_cell : ℕ := 1 + 100 * D + g
      let h6 := local_conc_step6.1 D g numCols hD hg hOfQ encOfQ
      let locQ := Classical.choose h6
      let _locNbrCol := Classical.choose (Classical.choose_spec h6)
      let locForm := Classical.choose (Classical.choose_spec (Classical.choose_spec h6))
      ∃ gOcc : ∀ (K : Type) [Field K],
          Fin numCols → (Fin numCols → Bool) → (Fin numCols → Bool) → K,
        (∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool),
          nbrPres myCol = true →
          (Finset.univ.filter fun c' : Fin numCols => c' ≠ myCol ∧ nbrPres c' = true).card ≤ g →
          ∀ s : Fin s_cell,
            locQ myCol nbrPres (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0) ∧
        ∀ (K : Type) [Field K] (R numHost : ℕ), 1 ≤ R →
          ∀ (adj : Fin numHost → Fin numHost → Bool),
            (∀ u v, adj u v = adj v u) →
            (∀ u, adj u u = false) →
            (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
            ∀ (col : Fin numHost → Fin numCols),
              (∀ u v, u ≠ v →
                (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
              ∀ (occ : Fin numHost → Bool),
                let nbrOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                  @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let nbrPres (h : Fin numHost) (c : Fin numCols) : Bool := (nbrOf h c).isSome
                let nbrOcc (h : Fin numHost) (c : Fin numCols) : Bool :=
                  match nbrOf h c with | none => false | some h' => occ h'
                ∀ (hZero : ∀ (h : Fin numHost) (s : Fin s_cell),
                    locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                      (fun _ _ _ => 0) s = 0),
                  (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
                    (locForm K (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                      (fun _ _ _ => 0)
                      (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
                        change (∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1)) =
                          hOfQ (locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false)
                            (fun _ _ _ => 0) s)
                        rw [hZero h s]
                        exact (encOfQ 0 Fin.elim0).2⟩)) ^ R) =
                  ∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = true),
                    (gOcc K (col h) (nbrPres h) (nbrOcc h)) ^ R) ∧
    -- (10b) Extended Pfaffian planting span + exact global `H_seams` seam-energy forcing
    ((∀ (K : Type) [Field K] (s M_gen N_max : ℕ), 1 ≤ s → 1 ≤ M_gen →
        let ν := s * M_gen
        ∀ (z : Fin s → K) (ξ : Fin ν → K),
          Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
          ∀ (h : Fin s → ℕ), (∀ i, h i % 2 = 0 ∧ h i < 2 * M_gen) →
            (∑ i : Fin s, Nat.sqrt (h i)) ≤ N_max →
            ∀ (L : (∀ i : Fin s, StrictPart (h i)) → K),
              ∃ α : Finset (Fin ν) → K,
                (∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_max ∧ T.card % 2 = 0) ∧
                ∀ (I : Fin s → Finset ℕ),
                  (∀ i : Fin s, ∀ m ∈ I i, m < M_gen) →
                  (∑ i : Fin s, (I i).card) ≤ N_max →
                  (∑ T : Finset (Fin ν), α T *
                    pfaffianList (cauchyPairEntry (Fin.append z ξ))
                      (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s κ, 0)) ++
                        (List.finRange s).flatMap fun i =>
                          ((I i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
                  if hEq : ∀ i : Fin s, (∑ m ∈ I i, (2 * m + 1)) = h i then
                    L (fun i => ⟨I i, hEq i⟩)
                  else 0) ∧
     (∀ (K : Type) [Field K] (numHost g s_vert M_gen N_max R : ℕ),
        1 ≤ g → 1 ≤ s_vert → 1 ≤ M_gen → 1 ≤ R →
        let s_cell : ℕ := s_vert + g
        let ν : ℕ := s_cell * M_gen
        ∀ (adj : Fin numHost → Fin numHost → Bool),
          (∀ u v, adj u v = adj v u) →
          (∀ u, adj u u = false) →
          (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
          let SeamIdx := { p : Fin numHost × Fin numHost // p.1.1 < p.2.1 ∧ adj p.1 p.2 = true }
          ∀ (seamAt : Fin numHost → Fin g → Option SeamIdx),
            (∀ h r₁ r₂, seamAt h r₁ = seamAt h r₂ → seamAt h r₁ ≠ none → r₁ = r₂) →
            (∀ h r e, seamAt h r = some e → e.1.1 = h ∨ e.1.2 = h) →
            (∀ e : SeamIdx,
              (∃ r : Fin g, seamAt e.1.1 r = some e) ∧
              (∃ r : Fin g, seamAt e.1.2 r = some e)) →
            ∀ (h_vert : Fin numHost → Fin s_vert → ℕ)
              (h_seam : SeamIdx → ℕ),
              (∀ h i, h_vert h i % 2 = 0 ∧ h_vert h i < 2 * M_gen) →
              (∀ e, h_seam e % 2 = 0) →
              let h_cell (h : Fin numHost) (s : Fin s_cell) : ℕ :=
                if hs : s.1 < s_vert then h_vert h ⟨s.1, hs⟩
                else match seamAt h ⟨s.1 - s_vert, by omega⟩ with
                  | none => 0
                  | some e => h_seam e
              ∀ (_hSeamSum : ∀ h : Fin numHost,
                  (∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) < 2 * M_gen)
                (_hNmax : ∀ h : Fin numHost,
                  (∑ i : Fin s_vert, Nat.sqrt (h_vert h i)) +
                  Nat.sqrt (g * ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e)
                    ≤ N_max)
                (z : Fin s_cell → K) (ξ : Fin ν → K),
                Function.Injective z → Function.Injective ξ → (∀ i κ, z i ≠ ξ κ) →
                ∀ (L : ∀ h : Fin numHost, (∀ s : Fin s_cell, StrictPart (h_cell h s)) → K)
                  (α : Fin numHost → Finset (Fin ν) → K),
                  (∀ (h : Fin numHost) (I : Fin s_cell → Finset ℕ),
                    (∀ s, ∀ m ∈ I s, m < M_gen) →
                    (∑ s : Fin s_cell, (I s).card) ≤ N_max →
                    (∑ T : Finset (Fin ν), α h T *
                      pfaffianList (cauchyPairEntry (Fin.append z ξ))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun s =>
                            ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m))) =
                    if hEq : ∀ s : Fin s_cell, (∑ m ∈ I s, (2 * m + 1)) = h_cell h s then
                      L h (fun s => ⟨I s, hEq s⟩)
                    else 0) →
                  ∀ (I_vert : ∀ h : Fin numHost, Fin R → ∀ i : Fin s_vert, StrictPart (h_vert h i)),
                    (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (h_seam e),
                      ∏ h : Fin numHost, ∏ sp : Fin R,
                        L h (fun s =>
                          if hs : s.1 < s_vert then
                            ⟨(I_vert h sp ⟨s.1, hs⟩).1, by simp [h_cell, hs, (I_vert h sp _).2]⟩
                          else
                            (match hm : seamAt h ⟨s.1 - s_vert, by omega⟩ with
                            | none => ⟨∅, by simp [h_cell, hs, hm]⟩
                            | some e => ⟨(I_seam e sp).1, by simp [h_cell, hs, hm, (I_seam e sp).2]⟩))) =
                    ∑ a : ∀ e : SeamIdx, StrictPartPow R (R * h_seam e),
                      ∏ h : Fin numHost, ∏ sp : Fin R,
                        ∑ T : Finset (Fin ν), α h T *
                          pfaffianList (cauchyPairEntry (Fin.append z ξ))
                            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                              (List.finRange s_cell).flatMap fun s =>
                                ((if hs : s.1 < s_vert then (I_vert h sp ⟨s.1, hs⟩).1
                                  else (match seamAt h ⟨s.1 - s_vert, by omega⟩ with
                                    | none => (∅ : Finset ℕ)
                                    | some e => (a e).1 sp)).sort (· ≤ ·)).map
                                  fun m => (Fin.castAdd ν s, m)))) ∧
    -- (10c) Hybrid `(A_even, A_odd, B)` chunked cell planting identity for arbitrary `I_A` & `N_gen`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K]
        (s_cell M_gen : ℕ), 1 ≤ s_cell → 1 ≤ M_gen →
      let ν := s_cell * M_gen
      ∀ (_hν : 1 < ν)
        (z_P : Fin s_cell → K) (ξ_P : Fin ν → K)
        (z_b : Fin s_cell → K) (ξ_b : Fin ν → K)
        (ξ : Fin ν → K),
        Function.Injective (Fin.append z_P ξ_P) →
        Function.Injective (Fin.append z_b ξ_b) →
        Function.Injective ξ →
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ_b) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) →
        ∀ (b N_max_br : ℕ), 1 ≤ b → 1 ≤ N_max_br →
          (∀ (τ : Fin ν → Fin (b + 1)) (N_gen : ℕ), (∑ κ : Fin ν, (τ κ).1) ≤ b * N_gen →
            let u : Fin ν → ℝ := fun κ =>
              (1 : ℝ) / (ν : ℝ) +
                min 1 (2 * max (((τ κ).1 : ℝ) / (b : ℝ)) (1 / (ν : ℝ)) +
                  (((τ κ).1 : ℝ) / (b : ℝ)) * (Real.log (ν : ℝ) / Real.log 2))
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) ∧
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) ∧
            (∑ κ : Fin ν, u κ) ≤ 3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ)) →
          (∀ (τ : Fin ν → Fin (b + 1)) (u : Fin ν → ℝ),
            (∀ κ : Fin ν, 1 / (ν : ℝ) ≤ u κ ∧ u κ ≤ 2) →
            (∀ κ : Fin ν, (Nat.choose b (τ κ).1 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) * u κ)) →
            ∀ (c_J : (∀ κ : Fin ν, Fin (Nat.choose b (τ κ).1)) → K) (d : ℕ), 1 ≤ d →
              let M_κ : Fin ν → ℕ := fun κ =>
                Nat.floor (2 * ((b : ℝ) * (2 * Real.log 2 * u κ) / lambdaConst) ^ 2)
              ∃ L : ∀ κ : Fin ν, Fin N_max_br →
                  ∀ h : Fin d → ∀ κ' : Fin ν, Fin (M_κ κ' + 1),
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (∀ r : Fin d, StrictPart (h r κ).1) →
                    (Fin d → Fin (Nat.choose b (τ κ).1)) → K,
                ∀ idx : ∀ κ : Fin ν, Fin d → Fin (Nat.choose b (τ κ).1),
                  (∏ r : Fin d, c_J (fun κ => idx κ r)) =
                    ∑ s : Fin N_max_br,
                      ∑ h : Fin d → ∀ κ : Fin ν, Fin (M_κ κ + 1),
                        ∑ w₀ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                          ∑ w₁ : ∀ κ : Fin ν, ∀ r : Fin d, StrictPart (h r κ).1,
                            (∏ κ : Fin ν, L κ s h (fun r => w₀ κ r) (fun r => w₁ κ r) (idx κ)) *
                            (∏ r : Fin d,
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₀ κ r)) *
                              pfaffianList (cauchyPairEntry ξ)
                                (cauchyVerts (m := fun κ => (h r κ).1) (fun κ => w₁ κ r)))) →
          ∀ (R_blk M_ch N_gen : ℕ), 1 ≤ R_blk → 1 ≤ M_ch →
            let R' := R_blk * M_ch
            let R := R' * b
            ∀ (α : Finset (Fin ν) → K),
              (∀ T : Finset (Fin ν), α T ≠ 0 → T.card ≤ N_gen ∧ T.card % 2 = 0) →
              let M_B_max := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
              let BType := Fin ν → Fin (b + 1)
              let E_B_tot_cap :=
                Nat.ceil (2 * (R_blk : ℝ) *
                  (2 * ((b : ℝ) * (2 * Real.log 2) / lambdaConst) ^ 2) *
                  (2 * (3 + (2 + Real.log (ν : ℝ) / Real.log 2) * (N_gen : ℝ))))
              ∃ (selW : ℕ)
                (plantTable :
                  ∀ (_hist : BType → Fin (R_blk + 1))
                    (_s_br : BType → Fin N_max_br)
                    (E_A_ch : Fin ν → Fin (R_blk * b + 1))
                    (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
                    (κ : Fin ν),
                    (Fin selW → Bool) →
                    StrictPartPow (R_blk * b) (E_A_ch κ).1 →
                    StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K),
                selW ≤ R_blk * (ν * (Nat.log 2 (b + 1) + 1) +
                  ν * (Nat.log 2 (M_B_max + 1) + 1)) ∧
                ∀ (I_A : Fin R → Fin s_cell → Finset ℕ),
                  (∏ sp : Fin R,
                    ∑ T : Finset (Fin ν), α T *
                      pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                        (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
                          (List.finRange s_cell).flatMap fun i =>
                            ((I_A sp i).sort (· ≤ ·)).map fun m => (Fin.castAdd ν i, m))) =
                  ∑ hist : Fin M_ch → BType → Fin (R_blk + 1),
                    if ∀ j : Fin M_ch, (∑ τ : BType, (hist j τ).1) = R_blk then
                      ∑ s_br : Fin M_ch → BType → Fin N_max_br,
                        ∑ E_A_ch : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
                          ∑ E_B_ch : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
                            if (∀ j : Fin M_ch,
                                  (∑ κ : Fin ν, (E_A_ch j κ).1) ≤ R_blk * b * N_gen ∧
                                  (∑ κ : Fin ν, (E_B_ch j κ).1) ≤ E_B_tot_cap ∧
                                  (∀ κ : Fin ν, (E_B_ch j κ).1 % 2 = 0)) then
                              ∏ j : Fin M_ch,
                                ∑ sel : Fin selW → Bool,
                                  ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_ch j κ).1,
                                    ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_ch j κ).1,
                                      if ∀ (κ : Fin ν) (r : Fin R_blk),
                                            (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                                            (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                                        (∏ κ : Fin ν,
                                          plantTable (hist j) (s_br j) (E_A_ch j) (E_B_ch j) κ
                                            sel (F_A κ) (F_B κ)) *
                                        (∏ sp : Fin (R_blk * b),
                                          let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                                            have hj := j.2; have hsp := sp.2
                                            have hR : R = M_ch * (R_blk * b) := by
                                              dsimp only [R, R']; ring
                                            rw [hR]
                                            calc j.1 * (R_blk * b) + sp.1
                                                < j.1 * (R_blk * b) + R_blk * b := by omega
                                              _ = (j.1 + 1) * (R_blk * b) := by ring
                                              _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                                          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                                            (cauchyVerts
                                              (m := Fin.append
                                                (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                              (Fin.addCases
                                                (motive := fun x => StrictPart (Fin.append
                                                  (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                (fun i => ⟨I_A spFull i, by simp⟩)
                                                (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                        (∏ sp : Fin (R_blk * b),
                                          pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                                            (cauchyVerts
                                              (m := Fin.append (fun _ => 0)
                                                (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                              (Fin.addCases
                                                (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                                (fun _ => ⟨∅, by simp⟩)
                                                (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                                        (∏ sp' : Fin (2 * R_blk),
                                          pfaffianList (cauchyPairEntry ξ)
                                            (cauchyVerts
                                              (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                              (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                                      else 0
                            else 0
                    else 0) ∧
    -- (10d) `A_odd` energy/width, crossing-parity bundle width, and `selW` width bounds
    (∀ (g ℓ_ar D F b P M_ch T R_blk : ℕ),
      1 ≤ g → 1 ≤ ℓ_ar → 1000 * (g + 1) ^ 2 + 10000 ≤ D →
      let c : ℕ := 2 * (ℓ_ar + 1) + 25
      let a_sc : ℕ := F ^ 3
      let s_cell : ℕ := 1 + 100 * D + g
      let M_gen : ℕ := 400000 * D ^ 2 * a_sc ^ 2
      let ν : ℕ := s_cell * M_gen
      let M_B_max : ℕ := Nat.floor (2 * ((b : ℝ) * (4 * Real.log 2) / lambdaConst) ^ 2)
      let R' : ℕ := R_blk * M_ch
      let R : ℕ := R' * b
      let H_en : ℕ := R * a_sc ^ 2
      let w_min : ℕ := (T + D ^ c - 1) / D ^ c
      let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
      M_ch = D ^ (2 * (ℓ_ar + 1) + 10) →
      max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F →
      1 ≤ R_blk → 1 ≤ b → b = F * P →
      R * a_sc ≤ T →
      2 * a_sc * b * M_ch * D ^ c ≤ T →
      (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1)) * D ^ c ≤ b →
      1000 * F * (R * (1000 * (g + 1) * D * a_sc)) ≤ H_en ∧
      (∀ E_odd : ℕ, F * E_odd ≤ E_cell_cap →
        1000 * (3 * Nat.sqrt (2 * (R_blk * b) * E_odd) + 3) ≤ w_min) ∧
      500 * ((650000 * g * D ^ 2) * (R_blk * b)) ≤ w_min ∧
      10000 * (R_blk * (ν * (Nat.log 2 (b + 1) + 1) + ν * (Nat.log 2 (M_B_max + 1) + 1))) ≤ w_min) := by
  sorry

end SimpleOmega94
