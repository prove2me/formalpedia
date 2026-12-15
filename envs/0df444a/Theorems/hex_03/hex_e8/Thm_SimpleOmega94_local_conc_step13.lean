-- Prove2me | Theorems.hex_03.hex_e8.Thm_SimpleOmega94_local_conc_step13
-- name    : SimpleOmega94.local_conc_step13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:04:33.736652+00:00
-- url     : https://prove2.me/theorems/03e83ba1-c752-5d47-90fa-da99ce4370d5
-- title:
--   Local Arity Concentration Step 13: Linial Color Reduction, Coupled Two-Cell Seam Crossing, and Color-Round Commutation
-- statement:
--   We establish the three structural bridges (Step 13) connecting the Step-12 initial three-layer planted state to the Step-14 multi-round cascade in the proof of Lemma 7.5 (local arity concentration):
--
--   1. **One-round Linial polynomial color reduction and bounded-round locality propagation (13a):**
--      - For every maximum host degree $g \ge 1$, ball radius $U \ge 1$, and threshold $B_0$, there exist $C_D \ge B_0$ and $q \ge 1$ with $(q^2)(2U) + 1 \le C_D$ and a deterministic local coloring function $\mathrm{linialColor}$ that transforms any proper coloring of $\Gamma^{2 R_{\mathrm{ball}}}$ ($R_{\mathrm{ball}} \ge 2U + 1$) using at most $C_D$ colors into a proper coloring of $\Gamma^{2U+1}$ using $q^2$ colors, inspecting only the $R_{\mathrm{ball}}$-ball around each cell.
--      - For any iterative cell-state recurrence $\mathrm{stSeq}$ in which at most $K_{\mathrm{act}}$ rounds are active and each active round depends only on the $r_{\mathrm{step}}$-hop neighborhood, the final state at any cell $h$ depends only on the initial data within $(K_{\mathrm{act}} \cdot r_{\mathrm{step}})$ hops of $h$.
--      - Analogously, for any reference-pointer recurrence $\mathrm{refSeq}$ advancing by at most $r_{\mathrm{step}}$ hops per active round over at most $K_{\mathrm{act}}$ active rounds, every resolved target vertex $u$ lies within $(K_{\mathrm{act}} \cdot r_{\mathrm{step}})$ hops of $h$.
--
--   2. **Coupled two-cell three-layer seam-crossing identity and $K(t)$ hop/expiration bounds (13b):**
--      - Across two adjacent cells with distinct evaluation points $\zeta : \mathrm{Fin}\,S \hookrightarrow K$ (over an algebra $K / \mathbb{F}_p$), combining a seam-crossing $H$-step (moving charge from $v$ through seam $e_1$), zero-clearing elimination of $v$ on the $A_{\mathrm{odd}}$ and $B$ layers, and a $K(t)$-arrival step on the neighbor cell across seam $e_2$ preserves the exact three-layer Cauchy–Pfaffian contraction as a signed weighted sum over updated seam partitions $a'_{\mathrm{seam}}$, arrival sites $u_2 \in \mathrm{active}_2$, and new energies $E'_A$ governed by `cauchy_cluster_fusion` (`twoPt`) and `local_conc_step1` (`seamShiftZ`).
--      - Accompanying integer inequalities control the energy change $E'_A$ on normal $K(t)$ hops (bounded by $E_u + m_A$ on non-seam targets, $E_u + (2g+1)(m_A + H_{\mathrm{en}})$ on seam targets, and strictly decreasing by at least $j + 2 H_{\mathrm{en}}$ on the $o$-site) and on expiration hops (forcing impossibility of the $o$-site branch and bounding the re-emitted seam energy by $(2g+1)(E_{\max} + m_A + 1)$).
--
--   3. **Disjoint non-adjacent $U$-balls and parallel-vs-sequential color-round commutation (13c):**
--      In any graph $\Gamma$ equipped with a proper coloring $\mathrm{col}' : \mathrm{Fin}\,\mathrm{numHost} \to \mathrm{Fin}\,K_{\mathrm{red}}$ of $\Gamma^{2U+1}$, distinct centers $h_1 \neq h_2$ of the same color $c$ have disjoint and non-adjacent $U$-balls, every cell lies within $U$ hops of at most one center of color $c$, and applying ball-local center updates $\mathrm{centerUpd}_{h_0}$ sequentially over all centers of color $c$ in any order produces the exact same global state as updating all cells in parallel by looking up their unique color-$c$ center within $U$ hops.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 13 (1-Round Linial Color Reduction, Bounded-Round Locality Propagation,
Coupled 2-Cell 3-Layer Seam Crossing, and Disjoint-Ball Color-Round Commutation):**
Exports the three structural bridges connecting `step12` (initial planted 3-layer state) to
`step14` (full multi-round cascade + `step9` compilation):
- **(13a)** 1-round Linial polynomial color reduction on `Γ^(2 * U + 1)` reducing any
  `numCols ≤ C_D` coloring of `Γ^(2 * R_ball)` (`R_ball ≥ 2 * U + 1`) to `q * q` colors with
  `(q * q) * (2 * U) + 1 ≤ C_D`, plus generic bounded-active-round `stSeq`/`refSeq` locality
  propagation lemmas.
- **(13b)** Coupled 2-cell 3-layer seam-crossing algebraic identity combining `step11a` (`H` seam
  branch), `step11c` (`A_odd` zero-clearing seam elimination), `step8.1` (`B` zero-clearing seam
  elimination), and `step11b` (`K(t)` arrival in the neighbor cell), plus `K(t)` single-hop and
  expiration energy/potential bounds.
- **(13c)** Disjoint non-adjacent `U`-ball lemma for proper colorings of `Γ^(2 * U + 1)` and
  parallel-vs-sequential color-round commutation theorem for ball-local graph updates. -/
theorem local_conc_step13 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    -- (13a) 1-round Linial polynomial color reduction + bounded-active-round locality propagation
    ((∀ (g U B₀ : ℕ), 1 ≤ g → 1 ≤ U →
        ∃ (C_D q : ℕ)
          (linialColor :
            ∀ (numCols : ℕ), Fin numCols → (Fin numCols → Bool) →
              (Fin numCols → Fin numCols → Bool) → Fin (q * q)),
          B₀ ≤ C_D ∧ 1 ≤ q ∧ 2 ≤ q * q ∧ (q * q) * (2 * U) + 1 ≤ C_D ∧
          ∀ (numCols numHost R_ball : ℕ),
            numCols ≤ C_D → 2 * U + 1 ≤ R_ball →
            ∀ (adj : Fin numHost → Fin numHost → Bool),
              (∀ u v, adj u v = adj v u) →
              (∀ u, adj u u = false) →
              (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
              let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
                Nat.rec (fun u v => u = v)
                  (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
              ∀ (col : Fin numHost → Fin numCols),
                (∀ u v, u ≠ v → walkReach (2 * R_ball) u v → col u ≠ col v) →
                let ballOf (h : Fin numHost) (c : Fin numCols) : Option (Fin numHost) :=
                  @dite _ (∃ h' : Fin numHost, walkReach R_ball h h' ∧ col h' = c)
                    (Classical.propDecidable _)
                    (fun hex => some (Classical.choose hex)) (fun _ => none)
                let col' (h : Fin numHost) : Fin (q * q) :=
                  linialColor numCols (col h)
                    (fun c => (ballOf h c).isSome)
                    (fun c₁ c₂ => match ballOf h c₁, ballOf h c₂ with
                      | some h₁, some h₂ => adj h₁ h₂
                      | _, _ => false)
                ∀ u v : Fin numHost, u ≠ v → walkReach (2 * U + 1) u v → col' u ≠ col' v) ∧
     (∀ (numHost K_act r_step : ℕ) (α β : Type)
        (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        ∀ (init : Fin numHost → α → β)
          (step : ℕ → Fin numHost → (Fin numHost → β) → β)
          (isActive : ℕ → Bool),
          (∀ r, isActive r = false → ∀ h prev, step r h prev = prev h) →
          (∀ r, isActive r = true → ∀ h prev₁ prev₂,
            (∀ h', walkReach r_step h h' → prev₁ h' = prev₂ h') →
            step r h prev₁ = step r h prev₂) →
          ∀ (N : ℕ), ((Finset.range N).filter fun r => isActive r = true).card ≤ K_act →
            let stSeq (ω : Fin numHost → α) : ℕ → Fin numHost → β :=
              Nat.rec (fun h => init h (ω h)) (fun r prev h => step r h prev)
            ∀ (h : Fin numHost) (ω₁ ω₂ : Fin numHost → α),
              (∀ h', walkReach (K_act * r_step) h h' → ω₁ h' = ω₂ h') →
              stSeq ω₁ N h = stSeq ω₂ N h) ∧
     (∀ (numHost numCols C_D K_act r_step R_ball numVerts : ℕ)
        (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        ∀ (col : Fin numHost → Fin numCols)
          (hostOf : Fin numVerts → Fin numHost)
          (ballOf : Fin numHost → Fin numCols → Option (Fin numHost)),
          (∀ h c h', ballOf h c = some h' → walkReach R_ball h h' ∧ col h' = c) →
          (∀ h, ballOf h (col h) = some h) →
          ∀ (ref0 : Fin numHost → Fin C_D → Option (Fin numVerts))
            (refRule : ℕ → Fin numHost → Fin C_D → Option (Fin numCols × Fin C_D))
            (isActive : ℕ → Bool),
            (∀ h idx u, ref0 h idx = some u → hostOf u = h) →
            (∀ r, isActive r = false → ∀ h idx, refRule r h idx = some (col h, idx)) →
            (∀ r, isActive r = true → ∀ h idx c' idx' h',
              refRule r h idx = some (c', idx') → ballOf h c' = some h' →
              walkReach r_step h h') →
            ∀ (N : ℕ), ((Finset.range N).filter fun r => isActive r = true).card ≤ K_act →
              let refSeq : ℕ → Fin numHost → Fin C_D → Option (Fin numVerts) :=
                Nat.rec ref0 (fun r prev h idx =>
                  match refRule r h idx with
                  | none => none
                  | some (c', idx') => match ballOf h c' with
                    | none => none
                    | some h' => prev h' idx')
              ∀ h idx u, refSeq N h idx = some u → walkReach (K_act * r_step) h (hostOf u))) ∧
    -- (13b) Coupled 2-cell 3-layer seam-crossing identity + `K(t)` hop & expiration bounds
    ((∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P e_b S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (active₁ seams₁ active₂ seams₂ : Finset (Fin S))
        (v o₁ e₁ o₂ e₂ : Fin S)
        (_hv₁ : v ∈ active₁) (_ho₁ : o₁ ∈ active₁) (_he₁ : e₁ ∈ active₁)
        (_hv₁_o₁ : v ≠ o₁) (_hv₁_e₁ : v ≠ e₁) (_he₁_o₁ : e₁ ≠ o₁)
        (_hs₁ : seams₁ ⊆ active₁) (_he₁_s₁ : e₁ ∈ seams₁) (_ho₁_s₁ : o₁ ∉ seams₁) (_hv₁_s₁ : v ∉ seams₁)
        (_he₂ : e₂ ∈ active₂) (_ho₂ : o₂ ∈ active₂) (_ho₂_e₂ : o₂ ≠ e₂)
        (_hs₂ : seams₂ ⊆ active₂) (_he₂_s₂ : e₂ ∈ seams₂) (_ho₂_s₂ : o₂ ∉ seams₂)
        (R R' L_cut L_A : ℕ) (_hLcut : 1 ≤ L_cut) (_hLA : 1 ≤ L_A)
        (E_ev₁ E_od₁ E_B₁ : Fin S → ℕ) (E_ev₂ : Fin S → ℕ)
        (E_seam E'_ev : ℕ),
        let P : ℕ := p ^ e_P
        let b : ℕ := p ^ e_b
        E_ev₁ e₁ = E_seam → E_od₁ e₁ = 0 → E_B₁ e₁ = 0 →
        E_ev₂ e₂ = E_seam →
        E'_ev + E_ev₁ v ≤ E_seam →
        (∀ u : Fin S, u ∉ active₁ → E_ev₁ u = 0 ∧ E_od₁ u = 0 ∧ E_B₁ u = 0) →
        (∀ u : Fin S, u ∉ active₂ → E_ev₂ u = 0) →
        let active₁' : Finset (Fin S) := active₁.erase v
        let E_od₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_od₁ u
        let E_B₁_tot := ∑ u ∈ active₁', if u = v then 0 else E_B₁ u
        let J_max_arr : Fin S → ℤ := fun u =>
          if u = o₂ then (seams₂.card * (L_A - 1) : ℤ)
          else if u ∈ seams₂ then -(L_A : ℤ) else -1
        ∀ (E'_od E'_B : ℕ),
          ∃ (oValid : Fin S → Fin (E_od₁_tot + 3 * E_od₁ v + 1) → Bool)
            (oCoeff : Fin S → Fin (E_od₁_tot + 3 * E_od₁ v + 1) → K)
            (bValid : Fin S → Fin (E_B₁_tot + 3 * E_B₁ v + 1) → Bool)
            (bCoeff : Fin S → Fin (E_B₁_tot + 3 * E_B₁ v + 1) → K)
            (w_arr : Fin (E_ev₁ v + 1) → Fin S → ℤ → K),
            (∀ u e', oValid u e' = true →
              let E_od₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_od₁ w
              let E''_O : Fin S → ℕ := fun w => if w = u then e'.1 else E_od₁_base w
              u ∈ active₁'.erase e₁ ∧ E''_O e₁ = 0 ∧ (∀ w, w ∉ active₁' → E''_O w = 0) ∧
              e'.1 % 2 = (E_od₁_base u + E_od₁ v) % 2 ∧
              (∀ c_w : ℕ, 3 ≤ c_w →
                E''_O o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E''_O w) ≤
                  E_od₁_base o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E_od₁_base w) + c_w * E_od₁ v)) ∧
            (∀ u e', bValid u e' = true →
              let E_B₁_base : Fin S → ℕ := fun w => if w = v then 0 else E_B₁ w
              let E''_B : Fin S → ℕ := fun w => if w = u then e'.1 else E_B₁_base w
              u ∈ active₁'.erase e₁ ∧ E''_B e₁ = 0 ∧ (∀ w, w ∉ active₁' → E''_B w = 0) ∧
              (∀ c_w : ℕ, 3 ≤ c_w →
                E''_B o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E''_B w) ≤
                  E_B₁_base o₁ + c_w * (∑ w ∈ active₁'.erase o₁, E_B₁_base w) + c_w * E_B₁ v)) ∧
            ∀ (I_ev₁ : ∀ u : Fin S, StrictPartPow R (E_ev₁ u))
              (I_od₁ : ∀ u : Fin S, StrictPartPow R (E_od₁ u))
              (I_B₁ : ∀ u : Fin S, StrictPartPow (2 * R') (E_B₁ u))
              (I_ev₂ : ∀ u : Fin S, StrictPartPow R (E_ev₂ u)),
              (∀ (u : Fin S) (r : Fin R'),
                (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ (I_B₁ u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
              (∑ a_seam : StrictPartPow R E_seam,
                (∑ F_ev : StrictPartPow R E'_ev,
                  (∏ sp : Fin R,
                    (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                      (∑ i ∈ a_seam.1 sp, (2 * i + 1))
                      ⟨a_seam.1 sp, rfl⟩ ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                  (∏ sp : Fin R,
                    pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                      (cauchyVerts
                        (m := fun w => if w = e₁ then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                          else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = e₁ then ⟨F_ev.1 sp, by simp [hw]⟩
                          else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                          else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩)))) *
                (∑ F_od : StrictPartPow R E'_od,
                  (∏ sp : Fin R,
                    (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) 0
                      ⟨∅, by simp⟩ ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                  (∏ sp : Fin R,
                    pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                      (cauchyVerts
                        (m := fun w => if w = e₁ then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                          else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = e₁ then ⟨F_od.1 sp, by simp [hw]⟩
                          else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                          else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩)))) *
                (∑ F_B : StrictPartPow (2 * R') E'_B,
                  if ∀ r : Fin R',
                      (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp' : Fin (2 * R'),
                      (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                        (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1)) 0
                        ⟨∅, by simp⟩ ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                    (∏ sp' : Fin (2 * R'),
                      pfaffianList (cauchyPairEntry ζ)
                        (cauchyVerts
                          (m := fun w => if w = e₁ then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                            else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                          (fun w => if hw : w = e₁ then ⟨F_B.1 sp', by simp [hw]⟩
                            else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                            else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
                  else 0) *
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                    (cauchyVerts
                      (m := fun w => if w = e₂ then ∑ i ∈ a_seam.1 sp, (2 * i + 1)
                        else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = e₂ then ⟨a_seam.1 sp, by simp [hw]⟩
                        else ⟨(I_ev₂ w).1 sp, by simp [hw]⟩)))) =
              (∏ sp : Fin R,
                (((-1 : ℤ) ^ (((I_ev₁ v).1 sp).card * (((I_ev₁ v).1 sp).card + 1) / 2)) : K)) *
              (∑ u_O ∈ active₁'.erase e₁,
                let symDiffO : Finset (Fin S) :=
                  Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e₁) ∨ (e₁ < w ∧ w ≤ u_O)
                let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffO,
                  ((∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1)) % 2) *
                  ((if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1)) % 2))
                signO *
                ∑ e'_O : Fin (E_od₁_tot + 3 * E_od₁ v + 1),
                  if oValid u_O e'_O = true then
                    oCoeff u_O e'_O *
                    (∑ F_outO : StrictPartPow R e'_O.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_outO.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_od₁ v).1 sp, (2 * i + 1))
                          (if u_O = v then 0 else ∑ i ∈ (I_od₁ u_O).1 sp, (2 * i + 1))
                          (if hu : u_O = v then ⟨∅, by simp [hu]⟩ else ⟨(I_od₁ u_O).1 sp, by simp [hu]⟩)
                          ⟨(I_od₁ v).1 sp, rfl⟩ ⟨F_outO.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                          (cauchyVerts
                            (m := fun w => if w = u_O then ∑ i ∈ F_outO.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_od₁ w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u_O then ⟨F_outO.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_od₁ w).1 sp, by simp [hw, hv']⟩))))
                  else 0) *
              (∑ u_B ∈ active₁'.erase e₁,
                ∑ e'_B : Fin (E_B₁_tot + 3 * E_B₁ v + 1),
                  if bValid u_B e'_B = true then
                    bCoeff u_B e'_B *
                    (∑ F_outB : StrictPartPow (2 * R') e'_B.1,
                      if ∀ r : Fin R',
                          (∑ i ∈ F_outB.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ F_outB.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp' : Fin (2 * R'),
                          (twoPt (∑ i ∈ F_outB.1 sp', (2 * i + 1))
                            (∑ i ∈ (I_B₁ v).1 sp', (2 * i + 1))
                            (if u_B = v then 0 else ∑ i ∈ (I_B₁ u_B).1 sp', (2 * i + 1))
                            (if hu : u_B = v then ⟨∅, by simp [hu]⟩ else ⟨(I_B₁ u_B).1 sp', by simp [hu]⟩)
                            ⟨(I_B₁ v).1 sp', rfl⟩ ⟨F_outB.1 sp', rfl⟩ : K)) *
                        (∏ sp' : Fin (2 * R'),
                          pfaffianList (cauchyPairEntry ζ)
                            (cauchyVerts
                              (m := fun w => if w = u_B then ∑ i ∈ F_outB.1 sp', (2 * i + 1)
                                else if w = v then 0 else ∑ i ∈ (I_B₁ w).1 sp', (2 * i + 1))
                              (fun w => if hw : w = u_B then ⟨F_outB.1 sp', by simp [hw]⟩
                                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                                else ⟨(I_B₁ w).1 sp', by simp [hw, hv']⟩)))
                      else 0)
                  else 0) *
              (∑ a'_seam : StrictPartPow R E'_ev,
                (∏ sp : Fin R,
                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                    (cauchyVerts
                      (m := fun w => if w = e₁ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                        else if w = v then 0 else ∑ i ∈ (I_ev₁ w).1 sp, (2 * i + 1))
                      (fun w => if hw : w = e₁ then ⟨a'_seam.1 sp, by simp [hw]⟩
                        else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                        else ⟨(I_ev₁ w).1 sp, by simp [hw, hv']⟩))) *
                (∑ j : Fin (E_ev₁ v + 1),
                  if (E_seam + E'_ev + j.1) % 2 = 0 ∧ j.1 % 2 = E_ev₁ v % 2 then
                    ∑ u₂ ∈ active₂,
                      let symDiffK : Finset (Fin S) :=
                        Finset.univ.filter fun w : Fin S => (u₂ < w ∧ w ≤ e₂) ∨ (e₂ < w ∧ w ≤ u₂)
                      let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiffK,
                        ((∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2) *
                        ((if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                          else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1)) % 2))
                      let E_A2_u : ℕ := if u₂ = e₂ then E'_ev else E_ev₂ u₂
                      let B_cap : ℕ := Int.toNat ((E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂)
                      signK *
                      ∑ E'_A : Fin (B_cap + 1),
                        if (E'_A.1 : ℤ) ≤ (E_A2_u + j.1 : ℤ) + 2 * J_max_arr u₂ ∧
                           E'_A.1 % 2 = (E_A2_u + j.1) % 2 then
                          w_arr j u₂ (((E'_A.1 : ℤ) - (E_A2_u + j.1 : ℤ)) / 2) *
                          (∑ y : StrictPartPow R j.1,
                            if ∀ sp : Fin R,
                                (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 =
                                (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1)) % 2 then
                              (∏ sp : Fin R,
                                (seamShiftZ (∑ i ∈ (I_ev₁ v).1 sp, (2 * i + 1))
                                  (∑ i ∈ y.1 sp, (2 * i + 1))
                                  ⟨(I_ev₁ v).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                              (∑ F_A : StrictPartPow R E'_A.1,
                                (∏ sp : Fin R,
                                  (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                                    (∑ i ∈ y.1 sp, (2 * i + 1))
                                    (if u₂ = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                                     else ∑ i ∈ (I_ev₂ u₂).1 sp, (2 * i + 1))
                                    (if hu : u₂ = e₂ then ⟨a'_seam.1 sp, by simp [hu]⟩
                                     else ⟨(I_ev₂ u₂).1 sp, by simp [hu]⟩)
                                    ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                                (∏ sp : Fin R,
                                  pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                                    (cauchyVerts
                                      (m := fun w => if w = u₂ then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                        else if w = e₂ then ∑ i ∈ a'_seam.1 sp, (2 * i + 1)
                                        else ∑ i ∈ (I_ev₂ w).1 sp, (2 * i + 1))
                                      (fun w => if hw : w = u₂ then ⟨F_A.1 sp, by simp [hw]⟩
                                        else if he : w = e₂ then ⟨a'_seam.1 sp, by rw [if_neg hw, if_pos he]⟩
                                        else ⟨(I_ev₂ w).1 sp, by simp [hw, he]⟩))))
                            else 0)
                        else 0
                  else 0))) ∧
     -- `K(t)` normal-hop & expiration-hop arithmetic inequalities
     (∀ (g s_cnt H_en m_A j E_u E'_A : ℕ),
        s_cnt ≤ g → j ≤ m_A →
        let L_A : ℕ := m_A + H_en + 1
        ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (-1) → E'_A ≤ E_u + m_A) ∧
        ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (s_cnt * (L_A - 1) : ℤ) →
          E'_A ≤ E_u + (2 * g + 1) * (m_A + H_en)) ∧
        ((E'_A : ℤ) ≤ (E_u + j : ℤ) + 2 * (-(L_A : ℤ)) →
          E'_A + j + 2 * H_en ≤ E_u)) ∧
     (∀ (g s_cnt E_max m_A j E_e E'_A : ℕ),
        s_cnt ≤ g → j ≤ m_A → E_e ≤ E_max →
        let L_A_exp : ℕ := E_max + m_A + 1
        (¬ ((E'_A : ℤ) ≤ (E_e + j : ℤ) + 2 * (-(L_A_exp : ℤ)))) ∧
        ((E'_A : ℤ) ≤ (0 + j : ℤ) + 2 * (s_cnt * (L_A_exp - 1) : ℤ) →
          E'_A ≤ (2 * g + 1) * (E_max + m_A + 1)))) ∧
    -- (13c) Disjoint non-adjacent `U`-balls + parallel-vs-sequential color-round commutation
    (∀ (numHost K_red U : ℕ) (adj : Fin numHost → Fin numHost → Bool),
      (∀ u v, adj u v = adj v u) →
      (∀ u, adj u u = false) →
      let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
        Nat.rec (fun u v => u = v)
          (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
      ∀ (col' : Fin numHost → Fin K_red),
        (∀ u v, u ≠ v → walkReach (2 * U + 1) u v → col' u ≠ col' v) →
        -- Disjoint non-adjacent `U`-balls for same-color centers
        (∀ c : Fin K_red, ∀ h₁ h₂ : Fin numHost,
          col' h₁ = c → col' h₂ = c → h₁ ≠ h₂ →
          ∀ u v : Fin numHost, walkReach U h₁ u → walkReach U h₂ v →
            u ≠ v ∧ adj u v = false) ∧
        -- Uniqueness of color-`c` center within `U` hops of any cell `h`
        (∀ c : Fin K_red, ∀ h h₁ h₂ : Fin numHost,
          col' h₁ = c → col' h₂ = c → walkReach U h₁ h → walkReach U h₂ h → h₁ = h₂) ∧
        -- Parallel color-`c` round equals sequential application of ball-local center updates
        (∀ (State : Type)
          (centerUpd : Fin numHost → (Fin numHost → State) → Fin numHost → State),
          -- `centerUpd h₀ st` leaves cells outside `B_Γ(h₀, U)` unchanged
          (∀ h₀ st h, ¬ walkReach U h₀ h → centerUpd h₀ st h = st h) →
          -- `centerUpd h₀ st h` for `h ∈ B_Γ(h₀, U)` depends only on `st` inside `B_Γ(h₀, U)`
          (∀ h₀ st₁ st₂ h, walkReach U h₀ h →
            (∀ h', walkReach U h₀ h' → st₁ h' = st₂ h') →
            centerUpd h₀ st₁ h = centerUpd h₀ st₂ h) →
          ∀ (c : Fin K_red) (centers : List (Fin numHost)),
            centers.Nodup →
            (∀ h₀, h₀ ∈ centers ↔ col' h₀ = c) →
            ∀ (st : Fin numHost → State) (h : Fin numHost),
              centers.foldl (fun cur h₀ => centerUpd h₀ cur) st h =
              @dite _ (∃ h₀ : Fin numHost, col' h₀ = c ∧ walkReach U h₀ h)
                (Classical.propDecidable _)
                (fun hex => centerUpd (Classical.choose hex) st h)
                (fun _ => st h))) := by
  sorry

end SimpleOmega94
