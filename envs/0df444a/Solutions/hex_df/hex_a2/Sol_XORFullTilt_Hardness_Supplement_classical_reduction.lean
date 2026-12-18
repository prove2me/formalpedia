-- Prove2me | solution 1 for XORFullTilt.Hardness.Supplement.classical_reduction
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:58.002308+00:00
-- url     : https://prove2.me/submissions/e1c5be7b-767f-49bb-bf55-57d36274bdb9

import Mathlib
import Definitions.hex_0c.hex_76.Def_XORFullTilt_Hardness_E3LIN
import Theorems.hex_b4.hex_38.Thm_XORFullTilt_Hardness_classical_cube_parity

open Matrix Kronecker

namespace CRaux

open XORFullTilt.Hardness

/-! ### Finite PMF integration -/

lemma bind_toReal {α β : Type} [Fintype α] (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a, (p a).toReal * ((f a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro a _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma sum_bind_toReal {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β)
    (F : β → ℝ) :
    ∑ b, ((p.bind f) b).toReal * F b = ∑ a, (p a).toReal * ∑ b, ((f a) b).toReal * F b := by
  simp only [bind_toReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma map_toReal {α β : Type} [Fintype α] [DecidableEq β] (p : PMF α) (f : α → β) (b : β) :
    ((p.map f) b).toReal = ∑ a, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

lemma sum_map_toReal {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (p : PMF α)
    (f : α → β) (F : β → ℝ) :
    ∑ b, ((p.map f) b).toReal * F b = ∑ a, (p a).toReal * F (f a) := by
  simp only [map_toReal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma uniform_toReal {α : Type} [Fintype α] [Nonempty α] (a : α) :
    (PMF.uniformOfFintype α a).toReal = 1 / Fintype.card α := by
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]

lemma pmf_sum_toReal {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  simp [this]

/-! ### Increasing triples are injective -/

lemma triple_inj {m : ℕ} (t : IncreasingTriple m) (i j : Fin 3) (h : t.val i = t.val j) :
    i = j := by
  obtain ⟨v, h01, h12⟩ := t
  simp only at h
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

variable {m : ℕ} (S : E3System m) (π : PMF (E3Question S))

/-! ### The value of the E3 game -/

lemma dv_e3 (A : E3Question S → Triple) (B : Fin m → Bool) :
    deterministicValue (e3Game S π) A B = ∑ r, (π r).toReal * ((1 / 3) * ∑ i : Fin 3,
      (if parity (A r) = r.val.1 ∧ A r i = B (r.val.2.val i) then (1 : ℝ) else 0)) := by
  classical
  unfold deterministicValue e3Game gameOfPMF
  simp only
  rw [← Fintype.sum_prod_type' (fun r y => _ * _)]
  rw [sum_bind_toReal]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [sum_map_toReal]
  simp only [uniform_toReal, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hex : ∀ b : Bool, (∃ j : Fin 3, r.val.2.val j = r.val.2.val i ∧ A r j = b) ↔ A r i = b := by
    intro b
    constructor
    · rintro ⟨j, hj, hb⟩
      rw [triple_inj _ _ _ hj] at hb
      exact hb
    · intro hb
      exact ⟨i, rfl, hb⟩
  simp only [hex]
  split_ifs <;> simp_all


/-! ### The value of the relaxed cube reduction -/

/-- The cube assignment seen by equation `r`: the shared vertex values, with the bottom value
flipped for parity one. -/
def gr (g : Option (Fin m) → Bool) (r : E3Question S) : Fin 4 → Bool :=
  fun x' => Bool.xor (g (localVertex r.val x')) (decide (x' = 0) && r.val.1)

lemma lv_f (r : E3Question S) (x' y : Fin 4) :
    (if localVertex r.val x' = none then Bool.xor (cube.f 0 y) r.val.1
      else cube.f (if localVertex r.val x' = some (r.val.2.val 0) then 1 else
        if localVertex r.val x' = some (r.val.2.val 1) then 2 else 3) y) =
      Bool.xor (cube.f x' y) (decide (x' = 0) && r.val.1) := by
  have h10 : r.val.2.val 1 ≠ r.val.2.val 0 := fun h => by
    have := triple_inj _ _ _ h; exact absurd this (by decide)
  have h20 : r.val.2.val 2 ≠ r.val.2.val 0 := fun h => by
    have := triple_inj _ _ _ h; exact absurd this (by decide)
  have h21 : r.val.2.val 2 ≠ r.val.2.val 1 := fun h => by
    have := triple_inj _ _ _ h; exact absurd this (by decide)
  fin_cases x' <;> simp [localVertex, h10, h20, h21]

lemma dv_red (g : Option (Fin m) → Bool) (h : E3Question S × Fin 4 → Bool) :
    deterministicValue (xorRelaxation (cubeReduction S π)).game g h =
      ∑ r, (π r).toReal * deterministicValue cube.game (gr S g r) (fun y => h (r, y)) := by
  classical
  unfold deterministicValue xorRelaxation cubeReduction tiltedOfPMF gameOfPMF
  simp only
  rw [← Fintype.sum_prod_type' (fun x ry => _ * _)]
  rw [sum_bind_toReal]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [sum_map_toReal]
  simp only [uniform_toReal, Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ => ?_
  have hf := lv_f S r x' y
  have hμ : cube.game.μ x' y = 1 / 16 := rfl
  have hD : ∀ a b, cube.game.D x' y a b = decide (Bool.xor a b = decide (x' ≠ y)) :=
    fun _ _ => rfl
  have hc : cube.f x' y = decide (x' ≠ y) := rfl
  dsimp only
  simp only [hf]
  rw [hμ, hD]
  simp only [gr, hc]
  norm_num
  cases g (localVertex r.val x') <;> cases h (r, y) <;> cases decide (x' = 0) <;>
    cases r.val.1 <;> cases decide (x' ≠ y) <;> simp


/-! ### Classical values over finite strategy sets -/

lemma dv_set_eq {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) :
    {v | ∃ g : X → A, ∃ h : Y → B, v = deterministicValue G g h} =
      Set.range (fun p : (X → A) × (Y → B) => deterministicValue G p.1 p.2) := by
  ext v
  constructor
  · rintro ⟨g, h, rfl⟩; exact ⟨(g, h), rfl⟩
  · rintro ⟨⟨g, h⟩, rfl⟩; exact ⟨g, h, rfl⟩

lemma le_classical {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] (G : MIPRE.Game X Y A B) (g : X → A) (h : Y → B) :
    deterministicValue G g h ≤ classicalValue G := by
  unfold classicalValue
  apply le_csSup
  · rw [dv_set_eq]; exact (Set.finite_range _).bddAbove
  · exact ⟨g, h, rfl⟩

lemma classical_attained {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [Nonempty A] [Nonempty B] (G : MIPRE.Game X Y A B) :
    ∃ g : X → A, ∃ h : Y → B, deterministicValue G g h = classicalValue G := by
  unfold classicalValue
  have hne : {v | ∃ g : X → A, ∃ h : Y → B, v = deterministicValue G g h}.Nonempty :=
    ⟨_, Classical.arbitrary (X → A), Classical.arbitrary (Y → B), rfl⟩
  have hfin : {v | ∃ g : X → A, ∃ h : Y → B, v = deterministicValue G g h}.Finite := by
    rw [dv_set_eq]; exact Set.finite_range _
  obtain ⟨g, h, hgh⟩ := hne.csSup_mem hfin
  exact ⟨g, h, hgh.symm⟩

/-! ### The cube: upper bounds and best responses -/

lemma dv_cube_le (g h : Fin 4 → Bool) :
    deterministicValue cube.game g h ≤ if fourParity g = false then 3 / 4 else 5 / 8 := by
  split_ifs with hg
  · rw [← classical_cube_parity.1]; exact le_classical _ g h
  · exact classical_cube_parity.2.2.1 g h (by simpa using hg)

/-- Number of even vertices `x` for which answer `true` at `y` wins. -/
def cnt (g : Fin 4 → Bool) (y : Fin 4) : ℕ :=
  (if Bool.xor (g 0) (decide ((0 : Fin 4) ≠ y)) then 1 else 0) +
  (if Bool.xor (g 1) (decide ((1 : Fin 4) ≠ y)) then 1 else 0) +
  (if Bool.xor (g 2) (decide ((2 : Fin 4) ≠ y)) then 1 else 0) +
  (if Bool.xor (g 3) (decide ((3 : Fin 4) ≠ y)) then 1 else 0)

/-- Bob's majority response. -/
def bestResp (g : Fin 4 → Bool) (y : Fin 4) : Bool := decide (3 ≤ cnt g y)

lemma cube_eq (g : Fin 4 → Bool) : g = ![g 0, g 1, g 2, g 3] := by
  funext i; fin_cases i <;> rfl

lemma dv_cube_best (g : Fin 4 → Bool) :
    (if fourParity g = false then (3 / 4 : ℝ) else 5 / 8) ≤
      deterministicValue cube.game g (bestResp g) := by
  have hμ : ∀ x y, cube.game.μ x y = 1 / 16 := fun _ _ => rfl
  have hD : ∀ x y a b, cube.game.D x y a b = decide (Bool.xor a b = decide (x ≠ y)) :=
    fun _ _ _ _ => rfl
  unfold deterministicValue
  simp only [hμ, hD, Fin.sum_univ_four]
  rw [cube_eq g]
  generalize g 0 = a
  generalize g 1 = b
  generalize g 2 = c
  generalize g 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bestResp, cnt, fourParity] <;> norm_num


/-! ### Per-equation facts for the E3 game -/

lemma triple_eq (t : Triple) : t = ![t 0, t 1, t 2] := by
  funext i; fin_cases i <;> rfl

lemma e3_le (a b : Triple) (c : Bool) :
    (1 / 3 : ℝ) * ∑ i : Fin 3, (if parity a = c ∧ a i = b i then (1 : ℝ) else 0) ≤
      if parity b = c then 1 else 2 / 3 := by
  rw [Fin.sum_univ_three, triple_eq a, triple_eq b]
  generalize a 0 = a0
  generalize a 1 = a1
  generalize a 2 = a2
  generalize b 0 = b0
  generalize b 1 = b1
  generalize b 2 = b2
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases c <;>
    simp [parity] <;> norm_num

/-- Alice's answer in the E3 game against Bob's assignment `b` on an equation of parity `c`. -/
def respE3 (b : Triple) (c : Bool) : Triple :=
  if parity b = c then b else fun i => if i = 0 then !b 0 else b i

lemma e3_resp (b : Triple) (c : Bool) :
    (1 / 3 : ℝ) * ∑ i : Fin 3,
      (if parity (respE3 b c) = c ∧ respE3 b c i = b i then (1 : ℝ) else 0) =
      if parity b = c then 1 else 2 / 3 := by
  rw [Fin.sum_univ_three, triple_eq b]
  generalize b 0 = b0
  generalize b 1 = b1
  generalize b 2 = b2
  cases b0 <;> cases b1 <;> cases b2 <;> cases c <;>
    simp [respE3, parity] <;> norm_num

lemma fp_gr (g : Option (Fin m) → Bool) (r : E3Question S) :
    fourParity (gr S g r) =
      Bool.xor (g none) (Bool.xor r.val.1 (parity (fun i => g (some (r.val.2.val i))))) := by
  simp only [fourParity, gr, localVertex, parity]
  simp

lemma sum_ite_split (w : E3Question S → ℝ) (p : E3Question S → Prop) [DecidablePred p]
    (a b : ℝ) : ∑ r, w r * (if p r then a else b) =
      a * ∑ r, (if p r then w r else 0) + b * (∑ r, w r - ∑ r, (if p r then w r else 0)) := by
  have h : ∀ r, w r * (if p r then a else b) =
      a * (if p r then w r else 0) + b * (w r - if p r then w r else 0) := by
    intro r; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]


end CRaux

open XORFullTilt.Hardness

open CRaux in
/-- Theorem 2.13, p.15 (corrected: completeness intercept 3/4).
    A single parity-zero equation gives input value 1 and cube value 3/4,
    contradicting the printed intercept 1 even at ε=1/100. -/
theorem solution {m : ℕ} (S : E3System m) (π : PMF (E3Question S))
    (ε : ℝ) (hε : 0 ≤ ε) :
    (classicalValue (e3Game S π) ≥ 1 - ε →
      classicalValue (xorRelaxation (cubeReduction S π)).game ≥ (3/4 : ℝ) - 3*ε/8) ∧
    (classicalValue (e3Game S π) < (5/6 : ℝ) + ε →
      classicalValue (xorRelaxation (cubeReduction S π)).game < (11/16 : ℝ) + 3*ε/8) := by
  classical
  have hπ : ∑ r, (π r).toReal = 1 := pmf_sum_toReal π
  have hπnn : ∀ r, 0 ≤ (π r).toReal := fun r => ENNReal.toReal_nonneg
  constructor
  · intro hc
    obtain ⟨A, B, hAB⟩ := classical_attained (e3Game S π)
    have h1 : deterministicValue (e3Game S π) A B ≤ ∑ r, (π r).toReal *
        (if parity (fun i => B (r.val.2.val i)) = r.val.1 then 1 else 2 / 3) := by
      rw [dv_e3]
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (e3_le (A r) (fun i => B (r.val.2.val i)) r.val.1) (hπnn r)
    let g : Option (Fin m) → Bool := fun o => o.elim false B
    let h : E3Question S × Fin 4 → Bool := fun ry => bestResp (gr S g ry.1) ry.2
    have h2 : ∑ r, (π r).toReal *
        (if parity (fun i => B (r.val.2.val i)) = r.val.1 then 3 / 4 else 5 / 8) ≤
        deterministicValue (xorRelaxation (cubeReduction S π)).game g h := by
      rw [dv_red]
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hπnn r)
      have hb := dv_cube_best (gr S g r)
      have hfp : (fourParity (gr S g r) = false) ↔
          (parity (fun i => B (r.val.2.val i)) = r.val.1) := by
        rw [fp_gr]
        simp only [g, Option.elim]
        cases r.val.1 <;> cases parity (fun i => B (r.val.2.val i)) <;> simp
      by_cases hs : parity (fun i => B (r.val.2.val i)) = r.val.1
      · rw [if_pos hs]; rw [if_pos (hfp.2 hs)] at hb; exact hb
      · rw [if_neg hs]; rw [if_neg (fun h' => hs (hfp.1 h'))] at hb; exact hb
    have h3 := le_classical (xorRelaxation (cubeReduction S π)).game g h
    rw [sum_ite_split, hπ] at h1 h2
    linarith
  · intro hs
    obtain ⟨g, h, hgh⟩ := classical_attained (xorRelaxation (cubeReduction S π)).game
    let τ : Fin m → Bool := fun v => Bool.xor (g (some v)) (g none)
    have hfp : ∀ r : E3Question S, (fourParity (gr S g r) = false) ↔
        (parity (fun i => τ (r.val.2.val i)) = r.val.1) := by
      intro r
      rw [fp_gr]
      simp only [τ, parity]
      cases g none <;> cases r.val.1 <;> cases g (some (r.val.2.val 0)) <;>
        cases g (some (r.val.2.val 1)) <;> cases g (some (r.val.2.val 2)) <;> simp
    have h1 : deterministicValue (xorRelaxation (cubeReduction S π)).game g h ≤
        ∑ r, (π r).toReal *
          (if parity (fun i => τ (r.val.2.val i)) = r.val.1 then 3 / 4 else 5 / 8) := by
      rw [dv_red]
      refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hπnn r)
      have hb := dv_cube_le (gr S g r) (fun y => h (r, y))
      by_cases hs' : parity (fun i => τ (r.val.2.val i)) = r.val.1
      · rw [if_pos hs']; rw [if_pos ((hfp r).2 hs')] at hb; exact hb
      · rw [if_neg hs']; rw [if_neg (fun h' => hs' ((hfp r).1 h'))] at hb; exact hb
    let A : E3Question S → Triple := fun r => respE3 (fun i => τ (r.val.2.val i)) r.val.1
    have h2 : deterministicValue (e3Game S π) A τ = ∑ r, (π r).toReal *
        (if parity (fun i => τ (r.val.2.val i)) = r.val.1 then 1 else 2 / 3) := by
      rw [dv_e3]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      exact e3_resp _ _
    have h3 := le_classical (e3Game S π) A τ
    rw [sum_ite_split, hπ] at h1 h2
    linarith
