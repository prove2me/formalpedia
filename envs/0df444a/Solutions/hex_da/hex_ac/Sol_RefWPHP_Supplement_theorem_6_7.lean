-- Prove2me | solution 1 for RefWPHP.Supplement.theorem_6_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:59:13.73015+00:00
-- url     : https://prove2.me/submissions/175bd1ee-65d1-4a27-a2df-a9c8ae63761a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_23.Def_RefWPHP_IsPKDerivation
import Definitions.hex_5a.hex_9f.Def_RefWPHP_LayeredRef
import Definitions.hex_5c.hex_29.Def_RefWPHP_sigma
import Definitions.hex_4d.hex_0d.Def_RefWPHP_refCNF
import Definitions.hex_73.hex_da.Def_RefWPHP_Supplement_Unsat
import Definitions.hex_dd.hex_a6.Def_RefWPHP_phpCNF
import Theorems.hex_3f.hex_31.Thm_RefWPHP_eq_3_39
import Theorems.hex_84.hex_e8.Thm_RefWPHP_Supplement_theorem_6_7_core

section
set_option autoImplicit false

namespace RefWPHP.Dev.Basic

open PKFormula

theorem isPK_snoc {V : Type} {d : ℕ} {Φ : Set (Cedent V)} {ρ : List (Cedent V)} {Γ : Cedent V}
    (h : IsPKDerivation d Φ ρ) (hs : PKStep Φ ρ Γ) (hd : ∀ φ ∈ Γ, depth φ ≤ d) :
    IsPKDerivation d Φ (ρ ++ [Γ]) := by
  intro i hi
  by_cases hlt : i < ρ.length
  · have := h i hlt
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact this
  · have hi' : i = ρ.length := by
      simp at hi; omega
    subst hi'
    simp
    exact ⟨hs, hd⟩

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

theorem depth_lit_pos {V : Type} (v : V) : depth (pos v) = 0 := by simp [depth]
theorem depth_lit_neg {V : Type} (v : V) : depth (neg v) = 0 := by simp [depth]

end RefWPHP.Dev.Basic

namespace RefWPHP.Dev.Basic
open PKFormula

end RefWPHP.Dev.Basic
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Size
open PKFormula RefWPHP.Dev.Basic

theorem size_or {V : Type} (l : List (PKFormula V)) : size (or l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

theorem size_and {V : Type} (l : List (PKFormula V)) : size (and l) = (l.map size).sum + 1 := by
  simp [size, List.attach_map_val]

end RefWPHP.Dev.Size
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Form
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

theorem ind {V : Type} {P : PKFormula V → Prop} (hpos : ∀ v, P (pos v)) (hneg : ∀ v, P (neg v))
    (hand : ∀ l, (∀ ψ ∈ l, P ψ) → P (and l)) (hor : ∀ l, (∀ ψ ∈ l, P ψ) → P (or l)) :
    ∀ φ, P φ := by
  intro φ
  induction φ using PKFormula.rec (motive_2 := fun l => ∀ ψ ∈ l, P ψ) with
  | pos v => exact hpos v
  | neg v => exact hneg v
  | and l ih => exact hand l ih
  | or l ih => exact hor l ih
  | nil => rename_i ψ h; simp at h
  | cons a l iha ihl =>
    rename_i ψ h
    rcases List.mem_cons.1 h with rfl | h
    · exact iha
    · exact ihl ψ h

variable {V W : Type}

theorem dual_and (l : List (PKFormula V)) : dual (and l) = or (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_or (l : List (PKFormula V)) : dual (or l) = and (l.map dual) := by
  simp [dual, List.attach_map_val]
theorem dual_pos (v : V) : dual (pos v : PKFormula V) = neg v := by simp [dual]
theorem dual_neg (v : V) : dual (neg v : PKFormula V) = pos v := by simp [dual]

theorem subst_pos (σ : V → PKFormula W) (v : V) : subst σ (pos v) = σ v := by simp [subst]
theorem subst_neg (σ : V → PKFormula W) (v : V) : subst σ (neg v) = dual (σ v) := by simp [subst]

theorem depth_and (l : List (PKFormula V)) : depth (and l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]
theorem depth_or (l : List (PKFormula V)) : depth (or l) = (l.map depth).foldr max 0 + 1 := by
  simp [depth, List.attach_map_val]

theorem depth_dual (φ : PKFormula V) : depth (dual φ) = depth φ := by
  induction φ using ind with
  | hpos v => simp [dual_pos, depth_lit_pos, depth_lit_neg]
  | hneg v => simp [dual_neg, depth_lit_pos, depth_lit_neg]
  | hand l ih =>
    rw [dual_and, depth_or, depth_and]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha
  | hor l ih =>
    rw [dual_or, depth_and, depth_or]
    congr 2
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => ih a ha


theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {d : ℕ} (h : ∀ x ∈ l, x ≤ d) : l.foldr max 0 ≤ d := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem depth_and_le (l : List (PKFormula V)) (d : ℕ) (h : ∀ φ ∈ l, depth φ ≤ d) :
    depth (and l) ≤ d + 1 := by
  rw [depth_and]
  have := foldr_max_le (l := l.map depth) (d := d) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha)
  omega

theorem depth_or_le' (l : List (PKFormula V)) (d : ℕ) (h : ∀ φ ∈ l, depth φ ≤ d) :
    depth (or l) ≤ d + 1 := by
  rw [depth_or]
  have := foldr_max_le (l := l.map depth) (d := d) (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact h a ha)
  omega

theorem depth_lt_or {l : List (PKFormula V)} {ψ : PKFormula V} (h : ψ ∈ l) :
    depth ψ + 1 ≤ depth (or l) := by
  rw [depth_or]
  have := le_foldr_max (l := l.map depth) (x := depth ψ) (List.mem_map.2 ⟨ψ, h, rfl⟩)
  omega

end RefWPHP.Dev.Form
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Gadget
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form

variable {V : Type}

end RefWPHP.Dev.Gadget
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.P51
open RefWPHP RefWPHP.Supplement PKFormula RefWPHP.Dev.Basic

section
variable {V : Type} {Φ : Set (Cedent V)} {d M : ℕ}

end

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {s : ℕ} (a : Fin n → Bool) {d : ℕ}

open RefVar

def ptr (side : Bool) (B B' : Fin (s + 1)) : RefVar n m s :=
  if side then lpoint B B' else rpoint B B'

variable (φ) in
abbrev Ax : Set (Cedent (RefVar n m s)) := refCNF φ s

theorem ax12 {side : Bool} {B B' : Fin (s + 1)} {i : Fin n} {ℓ : Lit n} (h : B' < B)
    (hℓ : ℓ ≠ (i, side)) :
    [neg (enable B), neg (res B i), neg (ptr side B B'), neg (lit B' ℓ), pos (lit B ℓ)] ∈
      Ax φ (s := s) := by
  cases side
  · exact Or.inr (Or.inl ⟨B, B', i, ℓ, h, hℓ, rfl⟩)
  · exact Or.inl ⟨B, B', i, ℓ, h, hℓ, rfl⟩

theorem ax3 {B : Fin (s + 1)} {A : Fin m} {ℓ : Lit n} (h : ℓ ∈ φ A) :
    [neg (enable B), neg (weak B A), pos (lit B ℓ)] ∈ Ax φ (s := s) :=
  Or.inr (Or.inr (Or.inl ⟨B, A, ℓ, h, rfl⟩))

theorem ax4 (B : Fin (s + 1)) :
    neg (enable B) :: neg (derived B) :: ((List.finRange n).map fun i => pos (res B i)) ∈
      Ax φ (s := s) := Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩)))

theorem ax5 (B : Fin (s + 1)) :
    neg (enable B) :: pos (derived B) :: ((List.finRange m).map fun A => pos (weak B A)) ∈
      Ax φ (s := s) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩))))

theorem ax67 (side : Bool) (B : Fin (s + 1)) :
    neg (enable B) :: neg (derived B) ::
      (((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (ptr side B B')) ∈
      Ax φ (s := s) := by
  cases side
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, rfl⟩)))))

theorem ax89 {side : Bool} {B B' : Fin (s + 1)} (h : B' < B) :
    [neg (enable B), neg (ptr side B B'), pos (enable B')] ∈ Ax φ (s := s) := by
  cases side
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨B, B', h, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨B, B', h, rfl⟩)))))))

theorem ax10 (ℓ : Lit n) : [neg (lit (Fin.last s) ℓ)] ∈ Ax φ (s := s) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨ℓ, rfl⟩)))))))))

theorem ax11 : [pos (enable (Fin.last s))] ∈ Ax φ (s := s) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))

end

end RefWPHP.Dev.P51
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.Calc
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget

variable {V : Type} {Φ : Set (Cedent V)} {N : ℕ}

end RefWPHP.Dev.Calc
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.SigmaSize
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size

section
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

end

end RefWPHP.Dev.SigmaSize
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

section blocks
variable {X : Type} {D W s : ℕ} {B : Fin (s + 1)} {root other : X} {grid : Fin D → Fin W → X}

end blocks

section main
variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D : ℕ}

variable (π : LayeredRef φ L D) {W N : ℕ}

structure Hyps (N n m L D W : ℕ) : Prop where
  four : 4 ≤ N
  hn : n + 4 ≤ N + 1
  hm : m + 2 ≤ N
  hL : L + 1 ≤ N
  hW : W + 2 ≤ N

variable {π}


end main
end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D W N : ℕ}

variable {π : LayeredRef φ L D}

end RefWPHP.Dev.L31
end

section
set_option autoImplicit false

namespace RefWPHP.Dev.L31
open PKFormula RefVar RefWPHP.Dev.Basic RefWPHP.Dev.Size RefWPHP.Dev.Form RefWPHP.Dev.Gadget
  RefWPHP.Dev.Calc RefWPHP.Dev.SigmaSize

variable {n m : ℕ} {φ : Fin m → Finset (Lit n)} {L D W N : ℕ}

/-- `s` and the parameters. -/
structure Setup (N n m L D s : ℕ) : Prop where
  H : Hyps N n m L D (s / D)
  hs : s + 2 ≤ N
  Ds : D ≤ s

variable {s : ℕ}

variable {π : LayeredRef φ L D}

/-- all candidate clauses -/
noncomputable def cands (φ : Fin m → Finset (Lit n)) (s : ℕ) :
    Finset (Cedent (RefVar n m s)) := by
  classical
  exact
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) × Fin n × Lit n =>
    [neg (enable x.1), neg (res x.1 x.2.2.1), neg (lpoint x.1 x.2.1),
      neg (lit x.2.1 x.2.2.2), pos (lit x.1 x.2.2.2)]) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) × Fin n × Lit n =>
    [neg (enable x.1), neg (res x.1 x.2.2.1), neg (rpoint x.1 x.2.1),
      neg (lit x.2.1 x.2.2.2), pos (lit x.1 x.2.2.2)]) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin m × Lit n =>
    [neg (enable x.1), neg (weak x.1 x.2.1), pos (lit x.1 x.2.2)]) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: neg (derived B) :: (List.finRange n).map fun i => pos (res B i)) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: pos (derived B) :: (List.finRange m).map fun A => pos (weak B A)) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: neg (derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (lpoint B B')) ∪
  (Finset.univ.image fun B : Fin (s+1) =>
    neg (enable B) :: neg (derived B) ::
      ((List.finRange (s + 1)).filter (· < B)).map fun B' => pos (rpoint B B')) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) =>
    [neg (enable x.1), neg (lpoint x.1 x.2), pos (enable x.2)]) ∪
  (Finset.univ.image fun x : Fin (s+1) × Fin (s+1) =>
    [neg (enable x.1), neg (rpoint x.1 x.2), pos (enable x.2)]) ∪
  (Finset.univ.image fun ℓ : Lit n => [neg (lit (Fin.last s) ℓ)]) ∪
  {[pos (enable (Fin.last s))]}

theorem refCNF_sub (φ : Fin m → Finset (Lit n)) (s : ℕ) :
    ∀ Γ ∈ refCNF φ s, Γ ∈ cands φ s := by
  intro Γ hΓ
  classical
  unfold cands
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases hΓ with ⟨B, B', i, ℓ, _, _, rfl⟩ | ⟨B, B', i, ℓ, _, _, rfl⟩ |
    ⟨B, A, ℓ, _, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, B', _, rfl⟩ |
    ⟨B, B', _, rfl⟩ | ⟨ℓ, rfl⟩ | rfl
  · iterate 10 left
    exact ⟨(B, B', i, ℓ), rfl⟩
  · iterate 9 left
    right; exact ⟨(B, B', i, ℓ), rfl⟩
  · iterate 8 left
    right; exact ⟨(B, A, ℓ), rfl⟩
  · iterate 7 left
    right; exact ⟨B, rfl⟩
  · iterate 6 left
    right; exact ⟨B, rfl⟩
  · iterate 5 left
    right; exact ⟨B, rfl⟩
  · iterate 4 left
    right; exact ⟨B, rfl⟩
  · iterate 3 left
    right; exact ⟨(B, B'), rfl⟩
  · iterate 2 left
    right; exact ⟨(B, B'), rfl⟩
  · left; right; exact ⟨ℓ, rfl⟩
  · right; rfl

theorem cands_card (S : Setup N n m L D s) (φ : Fin m → Finset (Lit n)) :
    (cands φ s).card ≤ N ^ 7 := by
  classical
  have h4 := S.H.four
  have hs : s + 1 ≤ N := by have := S.hs; omega
  have hn : n ≤ N := by have := S.H.hn; omega
  have hm : m ≤ N := by have := S.H.hm; omega
  have hl : n * 2 ≤ N * N := Nat.mul_le_mul hn (by omega)
  have p5 : ∀ a, a ≤ 5 → N ^ a ≤ N ^ 5 := fun a h => Nat.pow_le_pow_right (by omega) h
  have u : ∀ (A B : Finset (Cedent (RefVar n m s))) (a b : ℕ), A.card ≤ a → B.card ≤ b →
      (A ∪ B).card ≤ a + b := fun A B a b h1 h2 =>
    (Finset.card_union_le A B).trans (Nat.add_le_add h1 h2)
  have im : ∀ {α : Type} [Fintype α] (f : α → Cedent (RefVar n m s)), Fintype.card α ≤ N ^ 5 →
      (Finset.univ.image f).card ≤ N ^ 5 := fun f h =>
    Finset.card_image_le.trans (by simpa using h)
  have c1 : Fintype.card (Fin (s+1) × Fin (s+1) × Fin n × Lit n) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc (s+1) * ((s+1) * (n * (n * 2))) ≤ N * (N * (N * (N * N))) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul hs (Nat.mul_le_mul hn hl))
      _ = N ^ 5 := by ring
  have c3 : Fintype.card (Fin (s+1) × Fin m × Lit n) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    refine le_trans ?_ (p5 4 (by omega))
    calc (s+1) * (m * (n * 2)) ≤ N * (N * (N * N)) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul hm hl)
      _ = N ^ 4 := by ring
  have cB : Fintype.card (Fin (s+1)) ≤ N ^ 5 := by
    simp only [Fintype.card_fin]
    exact hs.trans (by simpa using p5 1 (by omega))
  have c2 : Fintype.card (Fin (s+1) × Fin (s+1)) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    refine le_trans ?_ (p5 2 (by omega))
    rw [pow_two]; exact Nat.mul_le_mul hs hs
  have cl : Fintype.card (Lit n) ≤ N ^ 5 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact hl.trans (by rw [← pow_two]; exact p5 2 (by omega))
  have c0 : ({[pos (enable (Fin.last s))]} : Finset (Cedent (RefVar n m s))).card ≤ N ^ 5 := by
    simp; exact Nat.one_le_pow _ _ (by omega)
  have total : (cands φ s).card ≤ N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 + N ^ 5 +
      N ^ 5 + N ^ 5 + N ^ 5 := by
    unfold cands
    exact u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (u _ _ _ _
      (u _ _ _ _ (u _ _ _ _ (u _ _ _ _ (im _ c1) (im _ c1)) (im _ c3)) (im _ cB)) (im _ cB))
      (im _ cB)) (im _ cB)) (im _ c2)) (im _ c2)) (im _ cl)) c0
  have h16 : 11 ≤ N ^ 2 := by
    have : 4 * 4 ≤ N * N := Nat.mul_le_mul h4 h4
    rw [pow_two]; omega
  have : 11 * N ^ 5 ≤ N ^ 2 * N ^ 5 := Nat.mul_le_mul_right _ h16
  have e : N ^ 2 * N ^ 5 = N ^ 7 := by ring
  omega

end RefWPHP.Dev.L31
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace RefWPHP.Dev.L67
open RefWPHP PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Form RefWPHP.Dev.Size

theorem size_dual {V : Type} : ∀ φ : PKFormula V, size (dual φ) = size φ
  | PKFormula.pos v => by simp [dual_pos, size]
  | PKFormula.neg v => by simp [dual_neg, size]
  | PKFormula.and l => by
      rw [dual_and, size_or, size_and, List.map_map]
      congr 2
      exact List.map_congr_left fun x hx => size_dual x
  | PKFormula.or l => by
      rw [dual_or, size_and, size_or, List.map_map]
      congr 2
      exact List.map_congr_left fun x hx => size_dual x
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hx
    simp +arith
    omega

def Sm {V : Type} (M : ℕ) (x : PKFormula V) : Prop := depth x ≤ 2 ∧ size x ≤ M

theorem sm_dual {V : Type} {M : ℕ} {x : PKFormula V} (h : Sm M x) : Sm M (dual x) :=
  ⟨by rw [depth_dual]; exact h.1, by rw [size_dual]; exact h.2⟩

theorem sm_pos {V : Type} {M : ℕ} (u : V) (h : 1 ≤ M) : Sm M (pos u) :=
  ⟨by simp [depth], by simpa [size] using h⟩

theorem sm_neg {V : Type} {M : ℕ} (u : V) (h : 1 ≤ M) : Sm M (neg u) :=
  ⟨by simp [depth], by simpa [size] using h⟩

theorem size_sum {V : Type} (l : List (PKFormula V)) {a b : ℕ} (hs : ∀ x ∈ l, size x ≤ b)
    (ha : l.length ≤ a) : (l.map size).sum ≤ a * b := by
  have := List.sum_le_card_nsmul (l.map size) b (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact hs x hx)
  simp only [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ ha)

theorem sm_or {V : Type} {M : ℕ} (l : List (PKFormula V)) {a b : ℕ} (d : ∀ x ∈ l, depth x ≤ 1)
    (hs : ∀ x ∈ l, size x ≤ b) (ha : l.length ≤ a) (h : a * b + 1 ≤ M) : Sm M (or l) := by
  refine ⟨depth_or_le' l 1 d, ?_⟩
  rw [size_or]
  have := size_sum l hs ha
  omega

theorem sm_and {V : Type} {M : ℕ} (l : List (PKFormula V)) {a b : ℕ} (d : ∀ x ∈ l, depth x ≤ 1)
    (hs : ∀ x ∈ l, size x ≤ b) (ha : l.length ≤ a) (h : a * b + 1 ≤ M) : Sm M (and l) := by
  refine ⟨depth_and_le l 1 d, ?_⟩
  rw [size_and]
  have := size_sum l hs ha
  omega

theorem sm_child {V : Type} {M : ℕ} {l : List (PKFormula V)} (h : Sm M (or l)) :
    ∀ x ∈ l, Sm M x := by
  intro x hx
  have h1 := depth_lt_or hx
  have h2 : size x ≤ (l.map size).sum := List.single_le_sum (by simp) _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h3 := h.1
  have h4 := h.2
  rw [size_or] at h4
  exact ⟨by omega, by omega⟩

/-! ### a small calculus with cost bounds -/

section
variable {V : Type} {Φ : Set (Cedent V)} {M : ℕ}

def Lt (M : ℕ) (Γ : Cedent V) : Prop := (∀ x ∈ Γ, Sm M x) ∧ Γ.length ≤ M

def Ok (Φ : Set (Cedent V)) (ρ : List (Cedent V)) : Prop := IsPKDerivation 2 Φ ρ

def Ext (Φ : Set (Cedent V)) (M : ℕ) (ρ : List (Cedent V)) (P : List (Cedent V) → Prop)
    (n : ℕ) : Prop :=
  ∃ E, Ok Φ (ρ ++ E) ∧ P (ρ ++ E) ∧ E.length ≤ n ∧ ∀ Δ ∈ E, Lt M Δ

def Has (Φ : Set (Cedent V)) (M : ℕ) (ρ : List (Cedent V)) (Γ : Cedent V) (n : ℕ) : Prop :=
  Ext Φ M ρ (fun σ => Γ ∈ σ) n

theorem ext_refl {ρ : List (Cedent V)} {P : List (Cedent V) → Prop} (h : Ok Φ ρ) (hp : P ρ)
    (n : ℕ) : Ext Φ M ρ P n := ⟨[], by simpa using h, by simpa using hp, by simp, by simp⟩

theorem ext_bind {ρ : List (Cedent V)} {P Q : List (Cedent V) → Prop} {n m k : ℕ}
    (h : Ext Φ M ρ P n) (f : ∀ ρ', Ok Φ ρ' → ρ ⊆ ρ' → P ρ' → Ext Φ M ρ' Q m)
    (hk : n + m ≤ k) : Ext Φ M ρ Q k := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  obtain ⟨F, g1, g2, g3, g4⟩ := f _ h1 (List.subset_append_left _ _) h2
  refine ⟨E ++ F, by simpa [List.append_assoc] using g1, by simpa [List.append_assoc] using g2,
    by simp; omega, fun Δ hΔ => ?_⟩
  rcases List.mem_append.1 hΔ with h | h
  · exact h4 _ h
  · exact g4 _ h

theorem ext_mono {ρ : List (Cedent V)} {P : List (Cedent V) → Prop} {n k : ℕ}
    (h : Ext Φ M ρ P n) (hk : n ≤ k) : Ext Φ M ρ P k := by
  obtain ⟨E, h1, h2, h3, h4⟩ := h
  exact ⟨E, h1, h2, h3.trans hk, h4⟩

theorem has_step {ρ : List (Cedent V)} {Γ : Cedent V} (h : Ok Φ ρ) (hs : PKStep Φ ρ Γ)
    (hΓ : Lt M Γ) : Has Φ M ρ Γ 1 :=
  ⟨[Γ], isPK_snoc h hs fun x hx => (hΓ.1 x hx).1, by simp, by simp, by simpa using hΓ⟩

def Av (Φ : Set (Cedent V)) (ρ : List (Cedent V)) (Γ : Cedent V) : Prop := Γ ∈ ρ ∨ Γ ∈ Φ

theorem av_mono {ρ ρ' : List (Cedent V)} {Γ : Cedent V} (h : Av Φ ρ Γ) (s : ρ ⊆ ρ') :
    Av Φ ρ' Γ := h.imp (fun x => s x) id

theorem has_weak {ρ : List (Cedent V)} {Γ Δ : Cedent V} (h : Ok Φ ρ) (ha : Av Φ ρ Γ)
    (hs : Γ ⊆ Δ) (hΔ : Lt M Δ) (hΓ : Lt M Γ) : Has Φ M ρ Δ 2 := by
  rcases ha with ha | ha
  · exact ext_mono (has_step h (PKStep.weak Γ Δ ha hs) hΔ) (by omega)
  · exact ext_bind (has_step h (PKStep.hyp Γ ha) hΓ)
      (fun ρ' h' _ m => has_step h' (PKStep.weak Γ Δ m hs) hΔ) le_rfl

/-- continue from a derived line. -/
theorem has_then {ρ : List (Cedent V)} {Γ Δ : Cedent V} {n m k : ℕ} (h : Has Φ M ρ Γ n)
    (f : ∀ ρ', Ok Φ ρ' → ρ ⊆ ρ' → Γ ∈ ρ' → Has Φ M ρ' Δ m) (hk : n + m ≤ k) : Has Φ M ρ Δ k :=
  ext_bind h f hk

/-- derive a `P`-line for every element of a list. -/
theorem has_all {α : Type} (G : α → Cedent V) (c : ℕ) {ρ0 : List (Cedent V)}
    (l : List α) (f : ∀ x ∈ l, ∀ σ, Ok Φ σ → ρ0 ⊆ σ → Has Φ M σ (G x) c) :
    ∀ σ, Ok Φ σ → ρ0 ⊆ σ → Ext Φ M σ (fun τ => ∀ x ∈ l, G x ∈ τ) (l.length * c) := by
  induction l with
  | nil => intro σ h _; exact ext_refl h (by simp) _
  | cons x l ih =>
    intro σ h hs
    refine ext_bind (f x (by simp) σ h hs) (fun σ1 h1 s1 m1 => ?_)
      (show c + l.length * c ≤ _ by simp only [List.length_cons]; rw [Nat.add_mul]; omega)
    obtain ⟨F, f1, f2, f3, f4⟩ := ih (fun y hy => f y (by simp [hy])) σ1 h1 (List.Subset.trans hs s1)
    refine ⟨F, f1, fun y hy => ?_, f3, f4⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_append_left _ m1
    · exact f2 y hy

theorem lt_app {Γ Δ : Cedent V} {a b : ℕ} (h1 : ∀ x ∈ Γ, Sm M x) (h2 : ∀ x ∈ Δ, Sm M x)
    (l1 : Γ.length ≤ a) (l2 : Δ.length ≤ b) (h : a + b ≤ M) : Lt M (Γ ++ Δ) :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x), by simp; omega⟩

theorem lt_cons {x : PKFormula V} {Γ : Cedent V} (h1 : Sm M x) (h2 : ∀ y ∈ Γ, Sm M y)
    (h : Γ.length + 1 ≤ M) : Lt M (x :: Γ) :=
  ⟨by simpa using ⟨h1, h2⟩, by simpa using h⟩

/-- `or l` out of an available cedent contained in `R ++ l`. -/
theorem has_or {ρ : List (Cedent V)} {A R l : Cedent V} (h : Ok Φ ρ) (ha : Av Φ ρ A)
    (lA : Lt M A) (hs : A ⊆ R ++ l) (dR : ∀ x ∈ R, Sm M x) (dor : Sm M (or l))
    (hl : R.length + l.length + 1 ≤ M) : Has Φ M ρ (or l :: R) 3 := by
  have dl := sm_child dor
  refine has_then (has_weak h ha hs (lt_app dR dl le_rfl le_rfl
    (by omega)) lA) (fun σ hσ _ m => ?_) (show 2 + 1 ≤ 3 by omega)
  exact has_step hσ (PKStep.orI l R m) (lt_cons dor dR (by omega))

/-- two disjunctions of literals out of one available cedent. -/
theorem has_or2 {ρ : List (Cedent V)} {A R l1 l2 : Cedent V} (h : Ok Φ ρ) (ha : Av Φ ρ A)
    (lA : Lt M A) (hs : A ⊆ l1 ++ l2 ++ R) (dR : ∀ x ∈ R, Sm M x)
    (dor1 : Sm M (or l1)) (dor2 : Sm M (or l2))
    (hl : R.length + l1.length + l2.length + 2 ≤ M) : Has Φ M ρ (or l1 :: or l2 :: R) 8 := by
  have d2 := sm_child dor2
  have dR2 : ∀ x ∈ l2 ++ R, Sm M x := fun x hx =>
    (List.mem_append.1 hx).elim (d2 x) (dR x)
  have e1 := has_or (R := l2 ++ R) (l := l1) h ha lA (by
    intro x hx
    have := hs hx
    simp only [List.mem_append] at this ⊢
    tauto) dR2 dor1 (by simp only [List.length_append]; omega)
  have lt1 : Lt M (or l1 :: (l2 ++ R)) := lt_cons dor1 dR2 (by simp; omega)
  refine has_then e1 (fun σ hσ _ m => ?_) (show 3 + 5 ≤ 8 by omega)
  have dR1 : ∀ x ∈ or l1 :: R, Sm M x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact dor1
    · exact dR x hx
  have e2 := has_or (R := or l1 :: R) (l := l2) hσ (Or.inl m) lt1 (by
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto) dR1 dor2 (by simp; omega)
  refine has_then e2 (fun τ hτ _ m2 => ?_) (show 3 + 2 ≤ 5 by omega)
  refine has_weak hτ (Or.inl m2) (by
      intro x hx
      simp only [List.mem_cons] at hx ⊢
      tauto) (lt_cons dor1 (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact dor2
        · exact dR x hx) (by simp; omega)) (lt_cons dor2 dR1 (by simp; omega))

/-- cut on a formula. -/
theorem has_cut {ρ : List (Cedent V)} {ψ : PKFormula V} {A B G : Cedent V} (h : Ok Φ ρ)
    (ha : Av Φ ρ A) (hb : Av Φ ρ B) (lA : Lt M A) (lB : Lt M B)
    (sA : A ⊆ ψ :: G) (sB : B ⊆ dual ψ :: G) (hψ : Sm M ψ) (hG : ∀ x ∈ G, Sm M x)
    (hl : G.length + 1 ≤ M) : Has Φ M ρ G 5 := by
  have l1 : Lt M (ψ :: G) := lt_cons hψ hG hl
  have l2 : Lt M (dual ψ :: G) := lt_cons (sm_dual hψ) hG hl
  refine has_then (has_weak h ha sA l1 lA) (fun ρ1 h1 s1 m1 => ?_) (show 2 + 3 ≤ 5 by omega)
  refine has_then (has_weak h1 (av_mono hb s1) sB l2 lB) (fun ρ2 h2 s2 m2 => ?_)
    (show 2 + 1 ≤ 3 by omega)
  exact has_step h2 (PKStep.cut1 ψ G (s2 m1) m2) ⟨hG, by omega⟩

/-- cut away a list of formulas. -/
theorem has_elim {C : Cedent V} (hC : ∀ x ∈ C, Sm M x) :
    ∀ (L : Cedent V), (∀ x ∈ L, Sm M x) → L.length + C.length + 1 ≤ M →
      ∀ ρ : List (Cedent V), Ok Φ ρ → Av Φ ρ (L ++ C) →
        (∀ x ∈ L, ∃ A, A ⊆ dual x :: C ∧ Lt M A ∧ Av Φ ρ A) →
        Ext Φ M ρ (fun σ => Av Φ σ C) (5 * L.length) := by
  intro L
  induction L with
  | nil => intro _ _ ρ h ha _; exact ext_refl h (by simpa using ha) _
  | cons v L ih =>
    intro dL hl ρ h ha hn
    simp only [List.length_cons] at hl
    have dL' : ∀ x ∈ L, Sm M x := fun x hx => dL x (by simp [hx])
    obtain ⟨A, sA, lA, aA⟩ := hn v (by simp)
    have dLC : ∀ x ∈ L ++ C, Sm M x := fun x hx =>
      (List.mem_append.1 hx).elim (dL' x) (hC x)
    have lvl : Lt M (v :: (L ++ C)) := lt_cons (dL v (by simp)) dLC (by simp; omega)
    refine ext_bind (has_cut (ψ := v) (G := L ++ C) h (by simpa using ha) aA lvl lA
      (List.Subset.refl _) (List.Subset.trans sA (List.cons_subset_cons _
        (List.subset_append_right _ _))) (dL v (by simp)) dLC (by simp; omega))
      (fun ρ1 h1 s1 m1 => ?_)
      (show 5 + 5 * L.length ≤ 5 * (v :: L).length by simp; omega)
    exact ih dL' (by omega) ρ1 h1 (Or.inl m1) (fun w hw => by
      obtain ⟨B, a, b, c⟩ := hn w (by simp [hw])
      exact ⟨B, a, b, av_mono c s1⟩)

/-- group blocks of disjuncts into disjunctions. -/
theorem has_group {α : Type} (g : α → Cedent V) (w : ℕ) (dg : ∀ a, Sm M (or (g a)))
    (lg : ∀ a, (g a).length ≤ w) {C : Cedent V} :
    ∀ (l : List α) (D : Cedent V), (∀ x ∈ D, Sm M x) → (∀ x ∈ C, Sm M x) →
      D.length + l.length * (w + 1) + C.length + w + 2 ≤ M →
      ∀ ρ : List (Cedent V), Ok Φ ρ → Av Φ ρ (l.flatMap g ++ D ++ C) → Lt M (l.flatMap g ++ D ++ C) →
        Has Φ M ρ (D ++ l.map (fun a => or (g a)) ++ C) (5 * l.length + 2) := by
  intro l
  induction l with
  | nil =>
    intro D dD dC hl ρ h ha lt
    refine ext_mono (has_weak h ha (by simp) (by
      rw [List.map_nil, List.append_nil]
      exact lt_app dD dC le_rfl le_rfl (by omega)) lt) (by simp)
  | cons a l ih =>
    intro D dD dC hl ρ h ha lt
    simp only [List.length_cons] at hl
    rw [Nat.add_mul] at hl
    have dflat : ∀ x ∈ l.flatMap g, Sm M x := by
      intro x hx
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.1 hx
      exact sm_child (dg b) x hb
    have lflat : (l.flatMap g).length ≤ l.length * w := by
      rw [List.length_flatMap]
      have := List.sum_le_card_nsmul (l.map fun b => (g b).length) w (by
        intro z hz
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hz
        exact lg b)
      simpa using this
    have hlw : l.length * w ≤ l.length * (w + 1) := Nat.mul_le_mul_left _ (by omega)
    set R : Cedent V := l.flatMap g ++ D ++ C with hR
    have dR : ∀ x ∈ R, Sm M x := by
      intro x hx
      simp only [hR, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      exacts [dflat x hx, dD x hx, dC x hx]
    have lR : R.length ≤ l.length * w + D.length + C.length := by simp only [hR, List.length_append]; omega
    have e1 := has_or (R := R) (l := g a) h ha lt (by
      intro x hx
      simp only [hR, List.flatMap_cons, List.mem_append] at hx ⊢
      tauto) dR (dg a) (by have := lg a; omega)
    have dor : Sm M (or (g a)) := dg a
    refine has_then e1 (fun σ hσ _ m => ?_)
      (show 3 + (2 + (5 * l.length + 2)) ≤ 5 * (a :: l).length + 2 by simp; omega)
    have dD' : ∀ x ∈ D ++ [or (g a)], Sm M x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact dD x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact dor
    have lt2 : Lt M (l.flatMap g ++ (D ++ [or (g a)]) ++ C) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_append] at hx
        rcases hx with (hx | hx | hx) | hx
        · exact dflat x hx
        · exact dD x hx
        · exact dD' x (List.mem_append_right _ hx)
        · exact dC x hx
      · simp only [List.length_append, List.length_singleton]; omega
    refine has_then (has_weak hσ (Or.inl m) (Δ := l.flatMap g ++ (D ++ [or (g a)]) ++ C) (by
      intro x hx
      simp only [hR, List.mem_cons, List.mem_append] at hx ⊢
      tauto) lt2 (lt_cons dor dR (by omega))) (fun τ hτ _ m2 => ?_) le_rfl
    have := ih (D ++ [or (g a)]) dD' dC (by simp only [List.length_append, List.length_singleton]; omega)
      τ hτ (Or.inl m2) lt2
    have e : D ++ [or (g a)] ++ l.map (fun b => or (g b)) ++ C =
        D ++ (a :: l).map (fun b => or (g b)) ++ C := by simp
    rw [e] at this
    exact this

end

/-! ### the substitution -/

structure Data (v mψ V M t s : ℕ) where
  ψ : Fin mψ → Finset (Lit v)
  γ : Fin M → Finset (Lit V)
  emb : Fin v → Fin V
  rz : Fin V → Option Bool
  idx : Fin mψ → Fin M
  i0 : Fin v
  emb_inj : Function.Injective emb
  rz_none : ∀ z, rz z = none ↔ ∃ i, emb i = z
  idx_ok : ∀ A, ∀ ℓ ∈ ψ A, (emb ℓ.1, ℓ.2) ∈ γ (idx A)
  sat : ∀ A', (∀ A, idx A ≠ A') → ∃ ℓ ∈ γ A', rz ℓ.1 = some ℓ.2
  ts : t ≤ s

section
variable {v mψ V M t s : ℕ} (X : Data v mψ V M t s)

open RefVar

def tb (j : Fin (s + 1)) : Option (Fin (t + 1)) :=
  if h : j.val < t then some ⟨j.val, by omega⟩ else if j.val = s then some (Fin.last t) else none

def lt_ (z : Fin V) : List (Fin V) := (List.finRange V).filter fun z' => decide (z' < z)

/-- the conjuncts of "z is the first pivot of b". -/
def conj (b : Fin (t + 1)) (z : Fin V) : Cedent (RefVar V M t) :=
  pos (res b z) :: (lt_ z).map fun z' => neg (res b z')

def nconj (b : Fin (t + 1)) (z : Fin V) : Cedent (RefVar V M t) :=
  neg (res b z) :: (lt_ z).map fun z' => pos (res b z')

def first (b : Fin (t + 1)) (z : Fin V) : PKFormula (RefVar V M t) := and (conj b z)

/-- which pointer of the target plays the role of pointer `side` when the pivot is `z`. -/
def ty (side : Bool) (z : Fin V) : Bool :=
  match X.rz z with
  | none => side
  | some β => !β

def pt (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) : RefVar V M t :=
  RefWPHP.Dev.P51.ptr (ty X side z) b b'

def pconj (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) : Cedent (RefVar V M t) :=
  conj b z ++ [pos (pt X side b b' z)]

def npconj (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) : Cedent (RefVar V M t) :=
  nconj b z ++ [neg (pt X side b b' z)]

def lp (side : Bool) (b b' : Fin (t + 1)) : PKFormula (RefVar V M t) :=
  or ((List.finRange V).map fun z => and (pconj X side b b' z))

def satL : List (Lit V) :=
  (Finset.univ.filter fun ℓ : Lit V => X.rz ℓ.1 = some ℓ.2).toList

def enc (b : Fin (t + 1)) : Cedent (RefVar V M t) :=
  pos (enable b) :: (satL X).map fun ℓ => neg (lit b ℓ)

def Ee (b : Fin (t + 1)) : Cedent (RefVar V M t) :=
  neg (enable b) :: (satL X).map fun ℓ => pos (lit b ℓ)

def Z : List (Fin V) := (List.finRange V).filter fun z => (X.rz z).isSome

def zs (i : Fin v) : List (Fin V) := X.emb i :: if i = X.i0 then Z X else []

def rs (i : Fin v) (b : Fin (t + 1)) : PKFormula (RefVar V M t) := or ((zs X i).map (first b))

def el (ℓ : Lit v) : Lit V := (X.emb ℓ.1, ℓ.2)

def sg : RefVar v mψ s → PKFormula (RefVar V M t)
  | .enable j => match tb (t := t) j with | none => or [] | some b => and (enc X b)
  | .derived j => match tb (t := t) j with | none => or [] | some b => pos (derived b)
  | .weak j A => match tb (t := t) j with | none => or [] | some b => pos (weak b (X.idx A))
  | .lit j ℓ => match tb (t := t) j with | none => or [] | some b => pos (lit b (el X ℓ))
  | .res j i => match tb (t := t) j with | none => or [] | some b => rs X i b
  | .lpoint j j' => match tb (t := t) j, tb (t := t) j' with
      | some b, some b' => lp X true b b' | _, _ => or []
  | .rpoint j j' => match tb (t := t) j, tb (t := t) j' with
      | some b, some b' => lp X false b b' | _, _ => or []

/-! ### basic facts -/

theorem tb_lt {j j' : Fin (s + 1)} (h : j' < j) {b b' : Fin (t + 1)}
    (e : tb (t := t) j = some b) (e' : tb (t := t) j' = some b') (ts : t ≤ s) : b' < b := by
  have hj : j'.val < j.val := h
  have hjs := j.isLt
  unfold tb at e e'
  have h1 : j'.val < t ∧ b'.val = j'.val := by
    split_ifs at e' with a c
    · simp only [Option.some.injEq] at e'; subst e'; exact ⟨a, rfl⟩
    · exact absurd c (by omega)
  show b'.val < b.val
  split_ifs at e with a c
  · simp only [Option.some.injEq] at e; subst e; simpa [h1.2] using hj
  · simp only [Option.some.injEq] at e; subst e; simp; omega

theorem tb_below {j : Fin (s + 1)} {b b'' : Fin (t + 1)} (e : tb (t := t) j = some b)
    (h : b'' < b) (ts : t ≤ s) :
    ∃ j' : Fin (s + 1), j' < j ∧ tb (t := t) j' = some b'' := by
  have hb : b''.val < b.val := h
  have hbt := b.isLt
  have h1 : b''.val < t := by omega
  have h2 : b''.val < j.val := by
    unfold tb at e
    split_ifs at e with a c
    · simp only [Option.some.injEq] at e; subst e; exact hb
    · omega
  refine ⟨⟨b''.val, by omega⟩, h2, ?_⟩
  unfold tb
  rw [dif_pos (by simpa using h1)]

theorem tb_last (ts : t ≤ s) : tb (t := t) (Fin.last s) = some (Fin.last t) := by
  unfold tb
  rw [dif_neg (by simpa using ts), if_pos (by simp)]

theorem lt_len (z : Fin V) : (lt_ z).length ≤ V := (List.length_filter_le _ _).trans (by simp)

theorem mem_lt (z z' : Fin V) : z' ∈ lt_ z ↔ z' < z := by simp [lt_]

theorem conj_len (b : Fin (t + 1)) (z : Fin V) : (conj (M := M) b z).length ≤ V + 1 := by
  simp [conj, lt_len]

theorem nconj_len (b : Fin (t + 1)) (z : Fin V) : (nconj (M := M) b z).length ≤ V + 1 := by
  simp [nconj, lt_len]

theorem d_conj (b : Fin (t + 1)) (z : Fin V) : ∀ x ∈ conj (M := M) b z, depth x = 0 := by
  intro x hx
  simp only [conj, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp [depth]

theorem d_nconj (b : Fin (t + 1)) (z : Fin V) : ∀ x ∈ nconj (M := M) b z, depth x = 0 := by
  intro x hx
  simp only [nconj, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp [depth]

theorem d_first (b : Fin (t + 1)) (z : Fin V) : depth (first (M := M) b z) ≤ 1 :=
  depth_and_le _ 0 fun x hx => (d_conj b z x hx).le

theorem dual_first (b : Fin (t + 1)) (z : Fin V) :
    dual (first (M := M) b z) = or (nconj b z) := by
  simp [first, conj, nconj, dual_and, dual_pos, dual_neg, Function.comp_def]

theorem d_pconj (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) :
    ∀ x ∈ pconj X side b b' z, depth x = 0 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact d_conj b z x hx
  · simp only [List.mem_singleton] at hx; subst hx; simp [depth]

theorem d_npconj (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) :
    ∀ x ∈ npconj X side b b' z, depth x = 0 := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact d_nconj b z x hx
  · simp only [List.mem_singleton] at hx; subst hx; simp [depth]

theorem npconj_len (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) :
    (npconj X side b b' z).length ≤ V + 2 := by
  simp [npconj, nconj, lt_len]

theorem pconj_len (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) :
    (pconj X side b b' z).length ≤ V + 2 := by
  simp [pconj, conj, lt_len]

theorem dual_lp (side : Bool) (b b' : Fin (t + 1)) :
    dual (lp X side b b') = and ((List.finRange V).map fun z => or (npconj X side b b' z)) := by
  simp [lp, pconj, npconj, conj, nconj, dual_or, dual_and, dual_pos, dual_neg, Function.comp_def]

theorem satL_len : (satL X).length ≤ 2 * V := by
  unfold satL
  rw [Finset.length_toList]
  refine (Finset.card_le_univ _).trans ?_
  simp [Nat.mul_comm]

theorem mem_satL (ℓ : Lit V) : ℓ ∈ satL X ↔ X.rz ℓ.1 = some ℓ.2 := by simp [satL]

theorem d_enc (b : Fin (t + 1)) : ∀ x ∈ enc X b, depth x = 0 := by
  intro x hx
  simp only [enc, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp [depth]

theorem d_Ee (b : Fin (t + 1)) : ∀ x ∈ Ee X b, depth x = 0 := by
  intro x hx
  simp only [Ee, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp [depth]

theorem Ee_len (b : Fin (t + 1)) : (Ee X b).length ≤ 2 * V + 1 := by
  have := satL_len X
  simp [Ee]; omega

theorem dual_enc (b : Fin (t + 1)) : dual (and (enc X b)) = or (Ee X b) := by
  simp [enc, Ee, dual_and, dual_pos, dual_neg, Function.comp_def]

def Q (V Mm : ℕ) : Prop := (V + 1) * (V + 3) + 1 ≤ Mm

theorem q_lin {V Mm : ℕ} (h : Q V Mm) : 2 * V + 4 ≤ Mm := by
  unfold Q at h
  have e : (V + 1) * (V + 3) = V * V + 4 * V + 3 := by ring
  omega

theorem len_one {V : Type} {x : PKFormula V} (h : depth x = 0) : size x ≤ 1 := by
  cases x with
  | pos u => simp [size]
  | neg u => simp [size]
  | and l => simp [depth] at h
  | or l => simp [depth] at h

variable {Mm : ℕ}

theorem sm0 {x : PKFormula (RefVar V M t)} (h : depth x = 0) (hq : Q V Mm) : Sm Mm x :=
  ⟨by omega, (len_one h).trans (by have := q_lin hq; omega)⟩

theorem sm_first (b : Fin (t + 1)) (z : Fin V) (hq : Q V Mm) : Sm Mm (first (M := M) b z) := by
  refine sm_and (conj b z) (a := V + 1) (b := 1) (fun x hx => by rw [d_conj b z x hx]; omega)
    (fun x hx => len_one (d_conj b z x hx)) (conj_len b z) ?_
  have := q_lin hq; omega

theorem sm_nc (b : Fin (t + 1)) (z : Fin V) (hq : Q V Mm) : Sm Mm (or (nconj (M := M) b z)) := by
  refine sm_or (nconj b z) (a := V + 1) (b := 1) (fun x hx => by rw [d_nconj b z x hx]; omega)
    (fun x hx => len_one (d_nconj b z x hx)) (nconj_len b z) ?_
  have := q_lin hq; omega

theorem sm_np (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) (hq : Q V Mm) :
    Sm Mm (or (npconj X side b b' z)) := by
  refine sm_or (npconj X side b b' z) (a := V + 2) (b := 1)
    (fun x hx => by rw [d_npconj X side b b' z x hx]; omega)
    (fun x hx => len_one (d_npconj X side b b' z x hx)) (npconj_len X side b b' z) ?_
  have := q_lin hq; omega

theorem sm_Ee (b : Fin (t + 1)) (hq : Q V Mm) : Sm Mm (or (Ee X b)) := by
  refine sm_or (Ee X b) (a := 2 * V + 1) (b := 1) (fun x hx => by rw [d_Ee X b x hx]; omega)
    (fun x hx => len_one (d_Ee X b x hx)) (Ee_len X b) ?_
  have := q_lin hq; omega

theorem sm_enc (b : Fin (t + 1)) (hq : Q V Mm) : Sm Mm (and (enc X b)) := by
  have e : (enc X b).length ≤ 2 * V + 1 := by
    have := satL_len X
    simp [enc]; omega
  refine sm_and (enc X b) (a := 2 * V + 1) (b := 1) (fun x hx => by rw [d_enc X b x hx]; omega)
    (fun x hx => len_one (d_enc X b x hx)) e ?_
  have := q_lin hq; omega

theorem size_pc (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) :
    size (and (pconj X side b b' z)) ≤ V + 3 := by
  rw [size_and]
  have := size_sum (pconj X side b b' z) (b := 1)
    (fun x hx => len_one (d_pconj X side b b' z x hx)) (pconj_len X side b b' z)
  omega

theorem d_pc (side : Bool) (b b' : Fin (t + 1)) (z : Fin V) :
    depth (and (pconj X side b b' z)) ≤ 1 :=
  depth_and_le _ 0 fun y hy => (d_pconj X side b b' z y hy).le

theorem sm_lp (side : Bool) (b b' : Fin (t + 1)) (hq : Q V Mm) : Sm Mm (lp X side b b') := by
  refine sm_or _ (a := V) (b := V + 3) (fun x hx => ?_) (fun x hx => ?_) (by simp) ?_
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact d_pc X side b b' z
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact size_pc X side b b' z
  · unfold Q at hq
    have : V * (V + 3) ≤ (V + 1) * (V + 3) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem zs_len (i : Fin v) : (zs X i).length ≤ V + 1 := by
  unfold zs
  split_ifs
  · simp only [List.length_cons, Z]
    exact Nat.succ_le_succ ((List.length_filter_le _ _).trans (by simp))
  · simp

theorem sm_rs (i : Fin v) (b : Fin (t + 1)) (hq : Q V Mm) : Sm Mm (rs X i b) := by
  refine sm_or _ (a := V + 1) (b := V + 2) (fun x hx => ?_) (fun x hx => ?_)
    (by simpa using zs_len X i) ?_
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact d_first b z
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    rw [first, size_and]
    have := size_sum (conj (M := M) b z) (b := 1)
      (fun x hx => len_one (d_conj b z x hx)) (conj_len b z)
    omega
  · unfold Q at hq
    have : (V + 1) * (V + 2) ≤ (V + 1) * (V + 3) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem sm_DP (side : Bool) (b b' : Fin (t + 1)) (hq : Q V Mm) :
    Sm Mm (and ((List.finRange V).map fun z => or (npconj X side b b' z))) := by
  refine sm_and _ (a := V) (b := V + 3) (fun x hx => ?_) (fun x hx => ?_) (by simp) ?_
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact depth_or_le' _ 0 fun y hy => (d_npconj X side b b' z y hy).le
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    rw [size_or]
    have := size_sum (npconj X side b b' z) (b := 1)
      (fun x hx => len_one (d_npconj X side b b' z x hx)) (npconj_len X side b b' z)
    omega
  · unfold Q at hq
    have : V * (V + 3) ≤ (V + 1) * (V + 3) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem sm_DR (i : Fin v) (b : Fin (t + 1)) (hq : Q V Mm) :
    Sm Mm (and ((zs X i).map fun z => or (nconj (M := M) b z))) := by
  refine sm_and _ (a := V + 1) (b := V + 2) (fun x hx => ?_) (fun x hx => ?_)
    (by simpa using zs_len X i) ?_
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact depth_or_le' _ 0 fun y hy => (d_nconj b z y hy).le
  · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    rw [size_or]
    have := size_sum (nconj (M := M) b z) (b := 1)
      (fun x hx => len_one (d_nconj b z x hx)) (nconj_len b z)
    omega
  · unfold Q at hq
    have : (V + 1) * (V + 2) ≤ (V + 1) * (V + 3) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem sm_bot (hq : Q V Mm) : Sm Mm (or [] : PKFormula (RefVar V M t)) :=
  sm_or _ (a := 0) (b := 0) (by simp) (by simp) (by simp) (by have := q_lin hq; omega)

theorem sm_top (hq : Q V Mm) : Sm Mm (and [] : PKFormula (RefVar V M t)) :=
  sm_and _ (a := 0) (b := 0) (by simp) (by simp) (by simp) (by have := q_lin hq; omega)

theorem sm_p (u : RefVar V M t) (hq : Q V Mm) : Sm Mm (pos u) :=
  sm_pos u (by have := q_lin hq; omega)

theorem sm_n (u : RefVar V M t) (hq : Q V Mm) : Sm Mm (neg u) :=
  sm_neg u (by have := q_lin hq; omega)

theorem d_sg (x : RefVar v mψ s) (hq : Q V Mm) : Sm Mm (sg X x) := by
  cases x with
  | enable j => simp only [sg]; split; exacts [sm_bot hq, sm_enc X _ hq]
  | derived j => simp only [sg]; split; exacts [sm_bot hq, sm_p _ hq]
  | weak j A => simp only [sg]; split; exacts [sm_bot hq, sm_p _ hq]
  | lit j ℓ => simp only [sg]; split; exacts [sm_bot hq, sm_p _ hq]
  | res j i => simp only [sg]; split; exacts [sm_bot hq, sm_rs X i _ hq]
  | lpoint j j' => simp only [sg]; split; exacts [sm_lp X _ _ _ hq, sm_bot hq]
  | rpoint j j' => simp only [sg]; split; exacts [sm_lp X _ _ _ hq, sm_bot hq]

/-! ### the translated clauses -/

abbrev Φt (X : Data v mψ V M t s) : Set (Cedent (RefVar V M t)) := refCNF X.γ t

def Big (v mψ V M t s : ℕ) : ℕ := v + mψ + V + M + t + s + 4

def Mx (v mψ V M t s : ℕ) : ℕ := 20 * (Big v mψ V M t s) ^ 2

def Cn (v mψ V M t s : ℕ) : ℕ := 200 * (Big v mψ V M t s) ^ 4

/-- derivability of the translation of a source cedent. -/
def Dr (Γ : Cedent (RefVar v mψ s)) : Prop :=
  ∀ ρ : List (Cedent (RefVar V M t)), Ok (Φt X) ρ →
    Has (Φt X) (Mx v mψ V M t s) ρ (Γ.map (subst (sg X))) (Cn v mψ V M t s)

structure Nums (v mψ V M t s B Mm C : ℕ) : Prop where
  hB : v + mψ + V + M + t + s + 4 ≤ B
  hM : 20 * B ^ 2 ≤ Mm
  hC : 200 * B ^ 4 ≤ C
  p2 : 4 * B ≤ B ^ 2
  p3 : 4 * B ^ 2 ≤ B ^ 3
  p4 : 4 * B ^ 3 ≤ B ^ 4

theorem Nums.q {v mψ V M t s B Mm C : ℕ} (N : Nums v mψ V M t s B Mm C) : Q V Mm := by
  have h1 := N.hB
  have h2 := N.hM
  have h3 := N.p2
  have e : (V + 1) * (V + 3) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
  have e2 : B * B = B ^ 2 := by ring
  unfold Q
  omega

theorem nums : Nums v mψ V M t s (Big v mψ V M t s) (Mx v mψ V M t s) (Cn v mψ V M t s) := by
  have h4 : 4 ≤ Big v mψ V M t s := by unfold Big; omega
  have key : ∀ k, 4 * (Big v mψ V M t s) ^ k ≤ (Big v mψ V M t s) ^ (k + 1) := by
    intro k
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ h4
  exact ⟨le_rfl, le_rfl, le_rfl, by simpa using key 1, key 2, key 3⟩

theorem d_map (Γ : Cedent (RefVar v mψ s)) (h : ∀ x ∈ Γ, depth x = 0) (hq : Q V Mm) :
    ∀ x ∈ Γ.map (subst (sg X)), Sm Mm x := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  cases x with
  | pos u => rw [subst_pos]; exact d_sg X u hq
  | neg u => rw [subst_neg]; exact sm_dual (d_sg X u hq)
  | and l => have := h _ hx; simp [depth] at this
  | or l => have := h _ hx; simp [depth] at this

/-- a clause containing `⊤`. -/
theorem dr_top {Γ : Cedent (RefVar v mψ s)} (h0 : ∀ x ∈ Γ, depth x = 0)
    (hl : Γ.length ≤ s + mψ + v + 6)
    (ht : (and [] : PKFormula (RefVar V M t)) ∈ Γ.map (subst (sg X))) : Dr X Γ := by
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have : (Γ.map (subst (sg X))).length ≤ Mx v mψ V M t s := by
    rw [List.length_map]
    have := N.hB; have := N.hM; have := N.p2
    omega
  have l0 : Lt (Mx v mψ V M t s) [(and [] : PKFormula (RefVar V M t))] :=
    ⟨by simpa using sm_top hq, by
      have := q_lin hq
      simp only [List.length_singleton]; omega⟩
  have C2 : 3 ≤ Cn v mψ V M t s := by
    have := N.hB; have := N.hC; have := N.p2; have := N.p3; have := N.p4
    omega
  refine has_then (has_step hρ (PKStep.andI [] [] (by simp)) l0) (fun σ hσ _ m => ?_)
    (show 1 + 2 ≤ _ by omega)
  exact has_weak hσ (Or.inl m) (by simpa using ht) ⟨d_map X Γ h0 hq, this⟩ l0

theorem dual_bot' : dual (or [] : PKFormula (RefVar V M t)) = and [] := by simp [dual_or]

/-- conclude from `Rest ++ Ee b` (the translated `¬enable` folded back). -/
theorem close_en {b : Fin (t + 1)} {ρ : List (Cedent (RefVar V M t))}
    {Rest G A : Cedent (RefVar V M t)}
    (h : Ok (Φt X) ρ) (ha : Av (Φt X) ρ A) (lA : Lt Mm A) (hs : A ⊆ Rest ++ Ee X b)
    (dR : ∀ x ∈ Rest, Sm Mm x) (hl : Rest.length + (2 * V + 1) + 1 ≤ Mm) (hq : Q V Mm)
    (hG : ∀ x, x = or (Ee X b) ∨ x ∈ Rest → x ∈ G) (lG : Lt Mm G) :
    Has (Φt X) Mm ρ G 5 := by
  have := Ee_len X b
  have e1 := has_or (R := Rest) (l := Ee X b) h ha lA hs dR (sm_Ee X b hq) (by omega)
  refine has_then e1 (fun σ hσ _ m => ?_) (show 3 + 2 ≤ 5 by omega)
  exact has_weak hσ (Or.inl m) (fun x hx => hG x (List.mem_cons.1 hx)) lG
    (lt_cons (sm_Ee X b hq) dR (by omega))

theorem sm_list {l : List (PKFormula (RefVar V M t))} (h : ∀ x ∈ l, depth x = 0) (hq : Q V Mm) :
    ∀ x ∈ l, Sm Mm x := fun x hx => sm0 (h x hx) hq

theorem dr12 (side : Bool) (j j' : Fin (s + 1)) (i : Fin v) (ℓ : Lit v) (hlt : j' < j)
    (hℓ : ℓ ≠ (i, side)) :
    Dr X [neg (enable j), neg (res j i), neg (RefWPHP.Dev.P51.ptr side j j'), neg (lit j' ℓ),
      pos (lit j ℓ)] := by
  set Γ : Cedent (RefVar v mψ s) := [neg (enable j), neg (res j i),
    neg (RefWPHP.Dev.P51.ptr side j j'), neg (lit j' ℓ), pos (lit j ℓ)] with hΓ
  have h0 : ∀ x ∈ Γ, depth x = 0 := by
    intro x hx
    simp only [hΓ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [depth]
  have lΓ : Γ.length ≤ s + mψ + v + 6 := by simp [hΓ]
  have hsp : sg X (RefWPHP.Dev.P51.ptr side j j') =
      (match tb (t := t) j, tb (t := t) j' with
        | some b, some b' => lp X side b b' | _, _ => or []) := by cases side <;> rfl
  cases hj : tb (t := t) j with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (enable j), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj]; exact dual_bot'
  | some b =>
  cases hj' : tb (t := t) j' with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (lit j' ℓ), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj']; exact dual_bot'
  | some b' =>
  intro ρ hρ
  have hb : b' < b := tb_lt hlt hj hj' X.ts
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have dΓ := d_map X Γ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  set l1 : Lit V := el X ℓ with hl1
  set DR : PKFormula (RefVar V M t) := and ((zs X i).map fun z => or (nconj b z)) with hDR
  set DP : PKFormula (RefVar V M t) :=
    and ((List.finRange V).map fun z => or (npconj X side b b' z)) with hDP
  set Lits : Cedent (RefVar V M t) := [neg (lit b' l1), pos (lit b l1)] ++ Ee X b with hLits
  have dLits : ∀ x ∈ Lits, Sm Mm x := by
    intro x hx
    simp only [hLits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · exact sm_n _ hq
    · exact sm_p _ hq
    · exact sm0 (d_Ee X b x hx) hq
  have lLits : Lits.length ≤ 2 * V + 3 := by
    have := Ee_len X b
    simp [hLits]; omega
  have dnc : ∀ z : Fin V, Sm Mm (or (nconj (M := M) b z)) := fun z => sm_nc b z hq
  have dnp : ∀ z : Fin V, Sm Mm (or (npconj X side b b' z)) := fun z => sm_np X side b b' z hq
  have dDP : Sm Mm DP := sm_DP X side b b' hq
  have dDR : Sm Mm DR := sm_DR X i b hq
  have lzs : (zs X i).length ≤ V + 1 := zs_len X i
  -- one pair (z, z₂)
  have pair : ∀ z ∈ zs X i, ∀ z₂ : Fin V, ∀ σ, Ok (Φt X) σ → ρ ⊆ σ →
      Has (Φt X) Mm σ (or (npconj X side b b' z₂) :: or (nconj b z) :: Lits) 9 := by
    intro z hz z₂ σ hσ _
    have ln := nconj_len (M := M) b z
    have lp2 := npconj_len X side b b' z₂
    have hlen : Lits.length + (npconj X side b b' z₂).length + (nconj (M := M) b z).length + 2
        ≤ Mm := by omega
    by_cases hz2 : z₂ = z
    · subst hz2
      have hne : (l1 : Lit V) ≠ (z₂, ty X side z₂) := by
        intro e
        have e1 : X.emb ℓ.1 = z₂ := congrArg Prod.fst e
        have e2 : ℓ.2 = ty X side z₂ := congrArg Prod.snd e
        have hrz : X.rz z₂ = none := (X.rz_none _).2 ⟨ℓ.1, e1⟩
        have e3 : ty X side z₂ = side := by simp [ty, hrz]
        rcases List.mem_cons.1 hz with h | h
        · rw [h] at e1
          have := X.emb_inj e1
          exact hℓ (Prod.ext this (e2.trans e3))
        · split_ifs at h
          · have := (List.mem_filter.1 h).2
            rw [hrz] at this
            simp at this
          · simp at h
      have ax := RefWPHP.Dev.P51.ax12 (φ := X.γ) (side := ty X side z₂) (B := b) (B' := b')
        (i := z₂) (ℓ := l1) hb hne
      have lax : Lt Mm ([neg (enable b), neg (res b z₂), neg (RefWPHP.Dev.P51.ptr (ty X side z₂) b b'),
          neg (lit b' l1), pos (lit b l1)] : Cedent (RefVar V M t)) := by
        refine ⟨fun x hx => ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        exacts [sm_n _ hq, sm_n _ hq, sm_n _ hq, sm_n _ hq, sm_p _ hq]
      refine ext_mono (has_or2 hσ (Or.inr ax) lax ?_ dLits (dnp z₂) (dnc z₂) hlen)
        (by omega : 8 ≤ 9)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.mem_append]
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (by simp [hLits, Ee])
      · exact Or.inl (Or.inr (by simp [nconj]))
      · exact Or.inl (Or.inl (by simp [npconj, pt]))
      · exact Or.inr (by simp [hLits])
      · exact Or.inr (by simp [hLits])
    · -- two different first pivots
      have lem : ∀ w : Fin V, ∀ τ, Ok (Φt X) τ → σ ⊆ τ →
          (neg (res b w) : PKFormula (RefVar V M t)) ∈ npconj X side b b' z₂ ++ nconj b z →
          (pos (res b w) : PKFormula (RefVar V M t)) ∈ npconj X side b b' z₂ ++ nconj b z →
          Has (Φt X) Mm τ (or (npconj X side b b' z₂) :: or (nconj b z) :: Lits) 9 := by
        intro w τ hτ _ h1 h2
        have l2 : Lt Mm [(pos (res b w) : PKFormula (RefVar V M t)), neg (res b w)] := by
          refine ⟨fun x hx => ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          exacts [sm_p _ hq, sm_n _ hq]
        refine has_then (has_step hτ (PKStep.lem (res b w)) l2) (fun τ1 h' _ m => ?_)
          (show 1 + 8 ≤ 9 by omega)
        refine has_or2 h' (Or.inl m) l2 ?_ dLits (dnp z₂) (dnc z) hlen
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_append_left _ h2
        · exact List.mem_append_left _ h1
      rcases lt_or_gt_of_ne hz2 with h | h
      · refine lem z₂ σ hσ (List.Subset.refl _)
          (List.mem_append_left _ (by simp [npconj, nconj]))
          (List.mem_append_right _ ?_)
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨z₂, (mem_lt _ _).2 h, rfl⟩)
      · refine lem z σ hσ (List.Subset.refl _)
          (List.mem_append_right _ (by simp [nconj]))
          (List.mem_append_left _ ?_)
        refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
        exact List.mem_map.2 ⟨z, (mem_lt _ _).2 h, rfl⟩
  -- all z₂, then all z
  have mid : ∀ z ∈ zs X i, ∀ σ, Ok (Φt X) σ → ρ ⊆ σ →
      Has (Φt X) Mm σ (DP :: or (nconj b z) :: Lits) (V * 9 + 1) := by
    intro z hz σ hσ hs
    have all := has_all (Φ := Φt X) (M := Mm)
      (fun z₂ => or (npconj X side b b' z₂) :: or (nconj b z) :: Lits) 9 (ρ0 := ρ)
      (List.finRange V) (fun z₂ _ τ hτ hs' => pair z hz z₂ τ hτ hs') σ hσ hs
    rw [List.length_finRange] at all
    refine ext_bind all (fun τ hτ _ m => ?_) le_rfl
    refine has_step hτ (PKStep.andI _ _ (fun x hx => ?_)) (lt_cons dDP (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact dnc z
      · exact dLits y hy) (by simp only [List.length_cons]; omega))
    obtain ⟨z₂, hz₂, rfl⟩ := List.mem_map.1 hx
    exact m z₂ hz₂
  have top : Has (Φt X) Mm ρ (DR :: DP :: Lits) ((V + 1) * (V * 9 + 3) + 1) := by
    have all := has_all (Φ := Φt X) (M := Mm)
      (fun z => or (nconj b z) :: DP :: Lits) (V * 9 + 3) (ρ0 := ρ) (zs X i)
      (fun z hz σ hσ hs => by
        refine has_then (mid z hz σ hσ hs) (fun τ hτ _ m => ?_) (show _ + 2 ≤ _ by omega)
        have l1' : Lt Mm (DP :: or (nconj b z) :: Lits) := lt_cons dDP (by
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact dnc z
          · exact dLits y hy) (by simp only [List.length_cons]; omega)
        refine has_weak hτ (Or.inl m) (by
          intro x hx
          simp only [List.mem_cons] at hx ⊢
          tauto) (lt_cons (dnc z) (by
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact dDP
            · exact dLits y hy) (by simp only [List.length_cons]; omega)) l1') ρ hρ
        (List.Subset.refl _)
    refine ext_bind all (fun τ hτ _ m => ?_)
      (show (zs X i).length * (V * 9 + 3) + 1 ≤ _ from
        Nat.add_le_add_right (Nat.mul_le_mul_right _ lzs) _)
    refine has_step hτ (PKStep.andI _ _ (fun x hx => ?_)) (lt_cons dDR (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact dDP
      · exact dLits y hy) (by simp only [List.length_cons]; omega))
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact m z hz
  have eG : Γ.map (subst (sg X)) = [or (Ee X b), DR, DP, neg (lit b' l1), pos (lit b l1)] := by
    simp only [hΓ, List.map_cons, List.map_nil, subst_neg, subst_pos, hsp, hj, hj']
    simp only [sg, hj, hj', dual_enc, rs, dual_or, dual_lp, dual_pos]
    simp only [hDR, hDP, hl1, el, List.map_map, Function.comp_def, dual_first]
  have cost : (V + 1) * (V * 9 + 3) + 1 + 5 ≤ Cc := by
    have h1 : (V + 1) * (V * 9 + 3) ≤ B * (9 * B) := Nat.mul_le_mul (by omega) (by omega)
    have e : B * (9 * B) = 9 * B ^ 2 := by ring
    omega
  refine has_then top (fun σ hσ _ m => ?_) cost
  have dR : ∀ x ∈ DR :: DP :: ([neg (lit b' l1), pos (lit b l1)] : Cedent (RefVar V M t)),
      Sm Mm x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [dDR, dDP, sm_n _ hq, sm_p _ hq]
  refine close_en X hσ (Or.inl m) (lt_cons dDR (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact dDP
      · exact dLits y hy) (by simp only [List.length_cons]; omega))
    (Rest := DR :: DP :: [neg (lit b' l1), pos (lit b l1)]) (by
      intro x hx
      simp only [hLits, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
      tauto) dR (by simp only [List.length_cons, List.length_nil]; omega) hq (by
      intro x hx
      rw [eG]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto) ⟨dΓ, by rw [eG]; simp only [List.length_cons, List.length_nil]; omega⟩

end

end RefWPHP.Dev.L67
end
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace RefWPHP.Dev.L67
open RefWPHP PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Form RefWPHP.Dev.Size

section
variable {v mψ V M t s : ℕ} (X : Data v mψ V M t s)

open RefVar

/-- a unit-size list of literals is a legal line. -/
theorem lt_lit {Mm : ℕ} (l : Cedent (RefVar V M t)) (h : ∀ x ∈ l, depth x = 0) (hl : l.length ≤ Mm)
    (hq : Q V Mm) : Lt Mm l := ⟨sm_list h hq, hl⟩

theorem lits0 (l : Cedent (RefVar V M t)) (h : ∀ x ∈ l, (∃ u, x = pos u) ∨ ∃ u, x = neg u) :
    ∀ x ∈ l, depth x = 0 := by
  intro x hx
  rcases h x hx with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> simp [depth]

theorem dr3 (j : Fin (s + 1)) (A : Fin mψ) (ℓ : Lit v) (hℓ : ℓ ∈ X.ψ A) :
    Dr X [neg (enable j), neg (weak j A), pos (lit j ℓ)] := by
  set Γ : Cedent (RefVar v mψ s) := [neg (enable j), neg (weak j A), pos (lit j ℓ)] with hΓ
  have h0 : ∀ x ∈ Γ, depth x = 0 := by
    intro x hx
    simp only [hΓ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [depth]
  have lΓ : Γ.length ≤ s + mψ + v + 6 := by simp [hΓ]
  cases hj : tb (t := t) j with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (enable j), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj]; exact dual_bot'
  | some b =>
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have dΓ := d_map X Γ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  have ax := RefWPHP.Dev.P51.ax3 (φ := X.γ) (B := b) (A := X.idx A) (ℓ := el X ℓ)
    (X.idx_ok A ℓ hℓ)
  have eG : Γ.map (subst (sg X)) = [or (Ee X b), neg (weak b (X.idx A)), pos (lit b (el X ℓ))] := by
    simp only [hΓ, List.map_cons, List.map_nil, subst_neg, subst_pos]
    simp only [sg, hj, dual_enc, dual_pos]
  have lax : Lt Mm ([neg (enable b), neg (weak b (X.idx A)), pos (lit b (el X ℓ))] :
      Cedent (RefVar V M t)) :=
    lt_lit _ (lits0 _ (by simp)) (by simp only [List.length_cons, List.length_nil]; omega) hq
  have R5 : Has (Φt X) Mm ρ (Γ.map (subst (sg X))) 5 := by
    refine close_en X (b := b) hρ (Or.inr ax) lax
      (Rest := [neg (weak b (X.idx A)), pos (lit b (el X ℓ))]) ?_ (sm_list (lits0 _ (by simp)) hq)
      (by simp only [List.length_cons, List.length_nil]; omega) hq ?_
      ⟨dΓ, by rw [eG]; simp only [List.length_cons, List.length_nil]; omega⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [Ee]
    · intro x hx
      rw [eG]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto
  exact ext_mono R5 (by omega)

/-- turn the pivot literals of a line into "first pivot" formulas. -/
theorem firsts {Mm : ℕ} (hq : Q V Mm) (b : Fin (t + 1)) (C : Cedent (RefVar V M t))
    (dC : ∀ x ∈ C, Sm Mm x) (hl : 2 * V + C.length + 2 ≤ Mm)
    (ρ : List (Cedent (RefVar V M t))) (h : Ok (Φt X) ρ)
    (ha : Av (Φt X) ρ ((List.finRange V).map (fun z => pos (res b z)) ++ C))
    (la : Lt Mm ((List.finRange V).map (fun z => pos (res b z)) ++ C)) :
    Has (Φt X) Mm ρ ((List.finRange V).map (first b) ++ C) (V * (3 * V + 6) + 2) := by
  have q1 := q_lin hq
  set f : ℕ → Fin V → PKFormula (RefVar V M t) :=
    fun k z => if z.val < k then pos (res b z) else first b z with hf
  have sf : ∀ k z, Sm Mm (f k z) := by
    intro k z
    simp only [hf]
    split_ifs
    · exact sm_p _ hq
    · exact sm_first b z hq
  have lline : ∀ k, Lt Mm ((List.finRange V).map (f k) ++ C) := by
    intro k
    refine ⟨fun x hx => ?_, by simp; omega⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
      exact sf k z
    · exact dC x hx
  have top : (List.finRange V).map (f V) = (List.finRange V).map (fun z => pos (res b z)) :=
    List.map_congr_left fun z _ => by simp [hf, z.isLt]
  have bot : (List.finRange V).map (f 0) = (List.finRange V).map (first b) :=
    List.map_congr_left fun z _ => by simp [hf]
  have step : ∀ k < V, ∀ σ, Ok (Φt X) σ → (List.finRange V).map (f (k + 1)) ++ C ∈ σ →
      Has (Φt X) Mm σ ((List.finRange V).map (f k) ++ C) (3 * V + 6) := by
    intro k hk σ hσ hm
    set z : Fin V := ⟨k, hk⟩ with hz
    set R : Cedent (RefVar V M t) :=
      ((List.finRange V).filter fun y => decide (y ≠ z)).map (f k) ++ C with hR
    have dR : ∀ x ∈ R, Sm Mm x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        exact sf k y
      · exact dC x hx
    have lR : R.length ≤ V + C.length := by
      simp only [hR, List.length_append, List.length_map]
      have := (List.length_filter_le (fun y => decide (y ≠ z)) (List.finRange V))
      simp only [List.length_finRange] at this
      omega
    have memR : ∀ y : Fin V, y ≠ z → f k y ∈ R := fun y hy =>
      List.mem_append_left _ (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨List.mem_finRange _, by
        simpa using hy⟩, rfl⟩)
    -- premises of the introduction
    have prem : ∀ x ∈ conj (M := M) b z, ∀ τ, Ok (Φt X) τ → σ ⊆ τ →
        Has (Φt X) Mm τ (x :: R) 3 := by
      intro x hx τ hτ hs
      have sx : Sm Mm x := sm0 (d_conj b z x hx) hq
      have lx : Lt Mm (x :: R) := lt_cons sx dR (by omega)
      rcases List.mem_cons.1 hx with rfl | hx
      · refine ext_mono (has_weak hτ (Or.inl (hs hm)) ?_ lx (lline (k + 1))) (by omega)
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy
          by_cases hw : w = z
          · subst hw
            have : f (k + 1) z = pos (res b z) := by simp [hf, hz]
            rw [this]; exact List.mem_cons_self
          · have : f (k + 1) w = f k w := by
              have : w.val ≠ k := fun e => hw (Fin.ext e)
              simp only [hf]
              by_cases c : w.val < k
              · rw [if_pos c, if_pos (by omega)]
              · rw [if_neg c, if_neg (by omega)]
            rw [this]
            exact List.mem_cons_of_mem _ (memR w hw)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hy)
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        have hwz : w < z := (mem_lt _ _).1 hw
        have hwk : w.val < k := hwz
        have mw : (pos (res b w) : PKFormula (RefVar V M t)) ∈ R := by
          have := memR w (ne_of_lt hwz)
          simpa [hf, hwk] using this
        have l2 : Lt Mm ([pos (res b w), neg (res b w)] : Cedent (RefVar V M t)) :=
          lt_lit _ (lits0 _ (by simp)) (by simp only [List.length_cons, List.length_nil]; omega) hq
        refine has_then (has_step hτ (PKStep.lem (res b w)) l2) (fun τ1 h' _ m => ?_)
          (show 1 + 2 ≤ 3 by omega)
        refine has_weak h' (Or.inl m) ?_ lx l2
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact List.mem_cons_of_mem _ mw
        · exact List.mem_cons_self
    have all := has_all (Φ := Φt X) (M := Mm) (fun x => x :: R) 3 (ρ0 := σ) (conj b z)
      prem σ hσ (List.Subset.refl _)
    have cl := conj_len (M := M) b z
    have intro_ : Has (Φt X) Mm σ (first b z :: R) ((V + 1) * 3 + 1) := by
      refine ext_bind all (fun τ hτ _ m => ?_)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ cl) 1)
      exact has_step hτ (PKStep.andI _ _ m) (lt_cons (sm_first b z hq) dR (by omega))
    refine has_then intro_ (fun τ hτ _ m => ?_) (show (V + 1) * 3 + 1 + 2 ≤ 3 * V + 6 by omega)
    refine ext_mono (has_weak hτ (Or.inl m) ?_ (lline k)
      (lt_cons (sm_first b z hq) dR (by omega))) (show 2 ≤ 2 from le_rfl)
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · refine List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_finRange _, ?_⟩)
      simp [hf, hz]
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
        exact List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_finRange _, rfl⟩)
      · exact List.mem_append_right _ hy
  have run : ∀ j ≤ V, ∀ σ, Ok (Φt X) σ → (List.finRange V).map (f j) ++ C ∈ σ →
      Has (Φt X) Mm σ ((List.finRange V).map (f 0) ++ C) (j * (3 * V + 6)) := by
    intro j
    induction j with
    | zero => intro _ σ hσ hm; exact ext_refl hσ hm _
    | succ k ih =>
      intro hk σ hσ hm
      refine has_then (step k (by omega) σ hσ hm) (fun τ hτ _ m => ih (by omega) τ hτ m)
        (by rw [Nat.add_mul]; omega)
  rw [← top] at ha la
  rw [← bot]
  refine has_then (has_weak h ha (List.Subset.refl _) la la) (fun σ hσ _ m => run V le_rfl σ hσ m)
    (by omega)

theorem mem_zs (z : Fin V) : ∃ i, z ∈ zs X i := by
  cases h : X.rz z with
  | none =>
    obtain ⟨i, hi⟩ := (X.rz_none z).1 h
    exact ⟨i, by simp [zs, hi]⟩
  | some β =>
    refine ⟨X.i0, ?_⟩
    simp only [zs, if_true]
    exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨List.mem_finRange _, by simp [h]⟩)

theorem dr4 (j : Fin (s + 1)) :
    Dr X (neg (enable j) :: neg (derived j) :: (List.finRange v).map fun i => pos (res j i)) := by
  set Γ : Cedent (RefVar v mψ s) :=
    neg (enable j) :: neg (derived j) :: (List.finRange v).map fun i => pos (res j i) with hΓ
  have h0 : ∀ x ∈ Γ, depth x = 0 := by
    intro x hx
    simp only [hΓ, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have lΓ : Γ.length ≤ s + mψ + v + 6 := by simp [hΓ]; omega
  cases hj : tb (t := t) j with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (enable j), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj]; exact dual_bot'
  | some b =>
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have dΓ := d_map X Γ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  have eG : Γ.map (subst (sg X)) =
      or (Ee X b) :: neg (derived b) :: (List.finRange v).map fun i => rs X i b := by
    simp only [hΓ, List.map_cons, List.map_map, subst_neg, Function.comp_def, subst_pos]
    simp only [sg, hj, dual_enc, dual_pos]
  have lEe := Ee_len X b
  set C : Cedent (RefVar V M t) := neg (derived b) :: Ee X b with hC
  have dC : ∀ x ∈ C, Sm Mm x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact sm_n _ hq
    · exact sm0 (d_Ee X b x hx) hq
  have lC : C.length ≤ 2 * V + 2 := by simp [hC]; omega
  have ax := RefWPHP.Dev.P51.ax4 (φ := X.γ) (s := t) b
  have sub : (neg (enable b) :: neg (derived b) :: (List.finRange V).map fun i => pos (res b i)) ⊆
      (List.finRange V).map (fun z => pos (res b z)) ++ C := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact List.mem_append_right _ (by simp [hC, Ee])
    · exact List.mem_append_right _ (by simp [hC])
    · exact List.mem_append_left _ hx
  have lax : Lt Mm (neg (enable b) :: neg (derived b) ::
      (List.finRange V).map fun i => (pos (res b i) : PKFormula (RefVar V M t))) := by
    refine lt_lit _ ?_ (by simp; omega) hq
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have lbig : Lt Mm ((List.finRange V).map (fun z => pos (res b z)) ++ C) := by
    refine ⟨fun x hx => ?_, by simp; omega⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
      exact sm_p _ hq
    · exact dC x hx
  have w1 := has_weak hρ (Or.inr ax) sub lbig lax
  have f1 : Has (Φt X) Mm ρ ((List.finRange V).map (first b) ++ C) (V * (3 * V + 6) + 4) :=
    has_then w1 (fun σ hσ _ m => firsts X hq b C dC (by omega) σ hσ (Or.inl m) lbig) (by omega)
  have g : ∀ i : Fin v, Sm Mm (or ((zs X i).map (first b))) := fun i => sm_rs X i b hq
  have lflat : ((List.finRange v).flatMap fun i => (zs X i).map (first (M := M) b)).length
      ≤ v * (V + 1) := by
    rw [List.length_flatMap]
    have := List.sum_le_card_nsmul ((List.finRange v).map fun i =>
      ((zs X i).map (first (M := M) b)).length) (V + 1) (by
        intro z hz
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
        simpa using zs_len X i)
    simpa using this
  have hvV : v * (V + 2) ≤ B ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hv1 : v * (V + 1) ≤ B ^ 2 := le_trans (Nat.mul_le_mul_left _ (by omega)) hvV
  have lsrc : Lt Mm (((List.finRange v).flatMap fun i => (zs X i).map (first b)) ++ [] ++ C) := by
    refine ⟨fun x hx => ?_, by simp only [List.append_nil, List.length_append]; omega⟩
    rw [List.append_nil] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hx
      exact sm_child (g i) x hi
    · exact dC x hx
  have f2 : Has (Φt X) Mm ρ
      (((List.finRange v).flatMap fun i => (zs X i).map (first b)) ++ [] ++ C)
      (V * (3 * V + 6) + 6) := by
    refine has_then f1 (fun σ hσ _ m => has_weak hσ (Or.inl m) ?_ lsrc ?_) (by omega)
    · intro x hx
      rw [List.append_nil]
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, hi⟩ := mem_zs X z
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
          List.mem_map.2 ⟨z, hi, rfl⟩⟩)
      · exact List.mem_append_right _ hx
    · refine ⟨fun x hx => ?_, by simp; omega⟩
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
        exact sm_first b z hq
      · exact dC x hx
  have f3 : Has (Φt X) Mm ρ ([] ++ (List.finRange v).map (fun i => or ((zs X i).map (first b))) ++ C)
      (V * (3 * V + 6) + 6 + (5 * v + 2)) := by
    refine has_then f2 (fun σ hσ _ m => ?_) le_rfl
    have := has_group (Φ := Φt X) (M := Mm) (fun i => (zs X i).map (first b)) (V + 1) g
      (fun i => by simpa using zs_len X i) (C := C) (List.finRange v) [] (by simp) dC (by
        have e : v * (V + 1 + 1) = v * (V + 2) := rfl
        simp only [List.length_nil, List.length_finRange]; omega) σ hσ (Or.inl m) lsrc
    simpa using this
  have cost : V * (3 * V + 6) + 6 + (5 * v + 2) + 5 ≤ Cc := by
    have h1 : V * (3 * V + 6) ≤ B * (3 * B) := Nat.mul_le_mul (by omega) (by omega)
    have e : B * (3 * B) = 3 * B ^ 2 := by ring
    omega
  refine has_then f3 (fun σ hσ _ m => ?_) cost
  set Rest : Cedent (RefVar V M t) :=
    neg (derived b) :: (List.finRange v).map fun i => rs X i b with hRest
  have dRest : ∀ x ∈ Rest, Sm Mm x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact sm_n _ hq
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact sm_rs X i b hq
  have lsm : Lt Mm ([] ++ (List.finRange v).map (fun i => or ((zs X i).map (first b))) ++ C) := by
    refine ⟨fun x hx => ?_, by
      simp only [List.nil_append, List.length_append, List.length_map, List.length_finRange]; omega⟩
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.nil_append] at hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact g i
    · exact dC x hx
  refine close_en X (b := b) hσ (Or.inl m) lsm (Rest := Rest) ?_ dRest (by simp only [hRest, List.length_cons, List.length_map, List.length_finRange]; omega) hq ?_
    ⟨dΓ, by
      rw [eG]; simp only [hRest, List.length_cons, List.length_map, List.length_finRange]; omega⟩
  · intro x hx
    rw [List.nil_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ hx
  · intro x hx
    rw [eG]
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx

theorem dr5 (j : Fin (s + 1)) :
    Dr X (neg (enable j) :: pos (derived j) :: (List.finRange mψ).map fun A => pos (weak j A)) := by
  set Γ : Cedent (RefVar v mψ s) :=
    neg (enable j) :: pos (derived j) :: (List.finRange mψ).map fun A => pos (weak j A) with hΓ
  have h0 : ∀ x ∈ Γ, depth x = 0 := by
    intro x hx
    simp only [hΓ, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have lΓ : Γ.length ≤ s + mψ + v + 6 := by simp [hΓ]; omega
  cases hj : tb (t := t) j with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (enable j), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj]; exact dual_bot'
  | some b =>
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have dΓ := d_map X Γ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  have eG : Γ.map (subst (sg X)) =
      or (Ee X b) :: pos (derived b) :: (List.finRange mψ).map fun A => pos (weak b (X.idx A)) := by
    simp only [hΓ, List.map_cons, List.map_map, subst_neg, Function.comp_def, subst_pos]
    simp only [sg, hj, dual_enc]
  have lEe := Ee_len X b
  set Rest : Cedent (RefVar V M t) :=
    pos (derived b) :: (List.finRange mψ).map fun A => pos (weak b (X.idx A)) with hRest
  have dRest0 : ∀ x ∈ Rest, depth x = 0 := by
    intro x hx
    simp only [hRest, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have lRest : Rest.length = mψ + 1 := by simp [hRest]
  set C : Cedent (RefVar V M t) := Rest ++ Ee X b with hC
  have dC : ∀ x ∈ C, Sm Mm x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact sm0 (dRest0 x hx) hq
    · exact sm0 (d_Ee X b x hx) hq
  have lC : C.length ≤ mψ + 2 * V + 2 := by simp only [hC, List.length_append]; omega
  set bad : List (Fin M) := (List.finRange M).filter fun A' => decide (∀ A, X.idx A ≠ A') with hbad
  have lbad : bad.length ≤ M := (List.length_filter_le _ _).trans (by simp)
  set L : Cedent (RefVar V M t) := bad.map fun A' => pos (weak b A') with hL
  have dL : ∀ x ∈ L, Sm Mm x := by
    intro x hx
    obtain ⟨A', _, rfl⟩ := List.mem_map.1 hx
    exact sm_p _ hq
  have lL : L.length ≤ M := by simpa [hL] using lbad
  have ax := RefWPHP.Dev.P51.ax5 (φ := X.γ) (s := t) b
  have lax : Lt Mm (neg (enable b) :: pos (derived b) ::
      (List.finRange M).map fun A => (pos (weak b A) : PKFormula (RefVar V M t))) := by
    refine lt_lit _ ?_ (by simp; omega) hq
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have sub : (neg (enable b) :: pos (derived b) :: (List.finRange M).map fun A => pos (weak b A)) ⊆
      L ++ C := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact List.mem_append_right _ (List.mem_append_right _ (by simp [Ee]))
    · exact List.mem_append_right _ (List.mem_append_left _ (by simp [hRest]))
    · obtain ⟨A', _, rfl⟩ := List.mem_map.1 hx
      by_cases h : ∀ A, X.idx A ≠ A'
      · exact List.mem_append_left _ (List.mem_map.2 ⟨A', List.mem_filter.2
          ⟨List.mem_finRange _, by simpa using h⟩, rfl⟩)
      · push Not at h
        obtain ⟨A, hA⟩ := h
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨A, List.mem_finRange _, by rw [hA]⟩)
  have lbig : Lt Mm (L ++ C) := by
    refine ⟨fun x hx => ?_, by simp only [List.length_append]; omega⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [dL x hx, dC x hx]
  have w1 := has_weak hρ (Or.inr ax) sub lbig lax
  have el_ : Ext (Φt X) Mm ρ (fun σ => Av (Φt X) σ C) (2 + 5 * L.length) := by
    refine ext_bind w1 (fun σ hσ _ m => ?_) le_rfl
    refine has_elim dC L dL (by omega) σ hσ (Or.inl m) (fun x hx => ?_)
    obtain ⟨A', hA', rfl⟩ := List.mem_map.1 hx
    have hA : ∀ A, X.idx A ≠ A' := by simpa using (List.mem_filter.1 hA').2
    obtain ⟨ℓ, hℓ, hr⟩ := X.sat A' hA
    have ax' := RefWPHP.Dev.P51.ax3 (φ := X.γ) (B := b) (A := A') (ℓ := ℓ) hℓ
    refine ⟨_, ?_, lt_lit _ (lits0 _ (by simp))
      (by simp only [List.length_cons, List.length_nil]; omega) hq, Or.inr ax'⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [dual_pos]
    rcases hy with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [Ee]))
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨ℓ, (mem_satL X ℓ).2 hr, rfl⟩)
  have cost : 2 + 5 * L.length + 5 ≤ Cc := by omega
  refine ext_bind el_ (fun σ hσ _ m => ?_) cost
  have lc : Lt Mm C := ⟨dC, by omega⟩
  refine close_en X (b := b) hσ m lc (Rest := Rest) (List.Subset.refl _) (sm_list dRest0 hq) (by omega) hq
    ?_ ⟨dΓ, by
      rw [eG]; simp only [List.length_cons, List.length_map, List.length_finRange]; omega⟩
  intro x hx
  rw [eG]
  rcases hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ hx

end

end RefWPHP.Dev.L67
end
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace RefWPHP.Dev.L67
open RefWPHP PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Form RefWPHP.Dev.Size

section
variable {v mψ V M t s : ℕ} (X : Data v mψ V M t s)

open RefVar

/-- from a failing first pivot or a failing pointer, the translated pointer. -/
theorem np_lp {Mm : ℕ} (hq : Q V Mm) (hM : 2 * V + 6 ≤ Mm) (side : Bool) (b b' : Fin (t + 1))
    (z : Fin V) (ρ : List (Cedent (RefVar V M t))) (h : Ok (Φt X) ρ) :
    Has (Φt X) Mm ρ [or (nconj b z), neg (pt X side b b' z), lp X side b b'] (3 * V + 20) := by
  set R : Cedent (RefVar V M t) := npconj X side b b' z with hR
  have dR : ∀ x ∈ R, Sm Mm x := sm_list (d_npconj X side b b' z) hq
  have lR : R.length ≤ V + 2 := npconj_len X side b b' z
  have spc : Sm Mm (and (pconj X side b b' z)) :=
    ⟨(d_pc X side b b' z).trans (by omega), (size_pc X side b b' z).trans (by omega)⟩
  have prem : ∀ x ∈ pconj X side b b' z, ∀ τ, Ok (Φt X) τ → ρ ⊆ τ →
      Has (Φt X) Mm τ (x :: R) 3 := by
    intro x hx τ hτ _
    have d0 := d_pconj X side b b' z x hx
    have sx : Sm Mm x := sm0 d0 hq
    have lx : Lt Mm (x :: R) := lt_cons sx dR (by omega)
    have key : ∃ u : RefVar V M t, (x = pos u ∧ neg u ∈ R) ∨ (x = neg u ∧ pos u ∈ R) := by
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, Or.inl ⟨rfl, by simp [hR, npconj, nconj]⟩⟩
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
          refine ⟨_, Or.inr ⟨rfl, ?_⟩⟩
          exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, hw, rfl⟩))
      · simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨_, Or.inl ⟨rfl, by simp [hR, npconj]⟩⟩
    obtain ⟨u, hu⟩ := key
    have l2 : Lt Mm ([pos u, neg u] : Cedent (RefVar V M t)) :=
      lt_lit _ (lits0 _ (by simp)) (by simp only [List.length_cons, List.length_nil]; omega) hq
    refine has_then (has_step hτ (PKStep.lem u) l2) (fun τ1 h' _ m => ?_)
      (show 1 + 2 ≤ 3 by omega)
    refine has_weak h' (Or.inl m) ?_ lx l2
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hu with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · rcases hy with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    · rcases hy with rfl | rfl
      · exact List.mem_cons_of_mem _ hm
      · exact List.mem_cons_self
  have all := has_all (Φ := Φt X) (M := Mm) (fun x => x :: R) 3 (ρ0 := ρ) (pconj X side b b' z)
    prem ρ h (List.Subset.refl _)
  have cl := pconj_len X side b b' z
  have intro_ : Has (Φt X) Mm ρ (and (pconj X side b b' z) :: R) ((V + 2) * 3 + 1) := by
    refine ext_bind all (fun τ hτ _ m => ?_) (Nat.add_le_add_right (Nat.mul_le_mul_right _ cl) 1)
    exact has_step hτ (PKStep.andI _ _ m) (lt_cons spc dR (by omega))
  refine has_then intro_ (fun τ hτ _ m => ?_)
    (show (V + 2) * 3 + 1 + (3 + (3 + 2)) ≤ 3 * V + 20 by omega)
  have slp : Sm Mm (lp X side b b') := sm_lp X side b b' hq
  have sn : Sm Mm (neg (pt X side b b' z)) := sm_n _ hq
  have e1 := has_or (Φ := Φt X) (M := Mm) (R := R)
    (l := (List.finRange V).map fun w => and (pconj X side b b' w)) hτ (Or.inl m)
    (lt_cons spc dR (by omega)) (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_append_right _ (List.mem_map.2 ⟨z, List.mem_finRange _, rfl⟩)
      · exact List.mem_append_left _ hy) dR slp (by
      simp only [List.length_map, List.length_finRange]; omega)
  refine has_then e1 (fun τ1 h1 _ m1 => ?_) le_rfl
  have l1 : Lt Mm (lp X side b b' :: R) := lt_cons slp dR (by omega)
  have two : ∀ x ∈ ([lp X side b b', neg (pt X side b b' z)] : Cedent (RefVar V M t)), Sm Mm x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [slp, sn]
  have e2 := has_or (Φ := Φt X) (M := Mm) (R := [lp X side b b', neg (pt X side b b' z)])
    (l := nconj b z) h1 (Or.inl m1) l1 (by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_append_left _ List.mem_cons_self
      · rcases List.mem_append.1 hy with hy | hy
        · exact List.mem_append_right _ hy
        · simp only [List.mem_singleton] at hy
          subst hy
          exact List.mem_append_left _ (by simp)) two (sm_nc b z hq) (by
      have := nconj_len (M := M) b z
      simp only [List.length_cons, List.length_nil]; omega)
  refine has_then e2 (fun τ2 h2 _ m2 => ?_) le_rfl
  have three : Lt Mm ([or (nconj b z), neg (pt X side b b' z), lp X side b b'] :
      Cedent (RefVar V M t)) := by
    refine ⟨fun x hx => ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [sm_nc b z hq, sn, slp]
  refine has_weak h2 (Or.inl m2) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    tauto) three (lt_cons (sm_nc b z hq) two (by
      simp only [List.length_cons, List.length_nil]; omega))

theorem dr67 (side : Bool) (j : Fin (s + 1)) :
    Dr X (neg (enable j) :: neg (derived j) ::
      ((List.finRange (s + 1)).filter (· < j)).map fun j' =>
        pos (RefWPHP.Dev.P51.ptr side j j')) := by
  set J := (List.finRange (s + 1)).filter (· < j) with hJ
  set Γ : Cedent (RefVar v mψ s) :=
    neg (enable j) :: neg (derived j) :: J.map fun j' => pos (RefWPHP.Dev.P51.ptr side j j') with hΓ
  have h0 : ∀ x ∈ Γ, depth x = 0 := by
    intro x hx
    simp only [hΓ, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have lJ : J.length ≤ s + 1 := (List.length_filter_le _ _).trans (by simp)
  have lΓ : Γ.length ≤ s + mψ + v + 6 := by
    simp only [hΓ, List.length_cons, List.length_map]; omega
  cases hj : tb (t := t) j with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (enable j), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj]; exact dual_bot'
  | some b =>
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have dΓ := d_map X Γ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  set Qs : Cedent (RefVar V M t) := J.map fun j' => sg X (RefWPHP.Dev.P51.ptr side j j') with hQs
  have dQ : ∀ x ∈ Qs, Sm Mm x := by
    intro x hx
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hx
    exact d_sg X _ hq
  have lQ : Qs.length ≤ s + 1 := by simpa [hQs] using lJ
  have eG : Γ.map (subst (sg X)) = or (Ee X b) :: neg (derived b) :: Qs := by
    simp only [hΓ, hQs, List.map_cons, List.map_map, subst_neg, Function.comp_def, subst_pos]
    simp only [sg, hj, dual_enc, dual_pos]
  have hlp : ∀ b'' : Fin (t + 1), b'' < b → lp X side b b'' ∈ Qs := by
    intro b'' hb
    obtain ⟨j', h1, h2⟩ := tb_below hj hb X.ts
    refine List.mem_map.2 ⟨j', List.mem_filter.2 ⟨List.mem_finRange _, by simpa using h1⟩, ?_⟩
    have hsp : sg X (RefWPHP.Dev.P51.ptr side j j') =
        (match tb (t := t) j, tb (t := t) j' with
          | some b, some b' => lp X side b b' | _, _ => or []) := by cases side <;> rfl
    rw [hsp, hj, h2]
  have lEe := Ee_len X b
  set C : Cedent (RefVar V M t) := Qs ++ (neg (derived b) :: Ee X b) with hC
  have dC : ∀ x ∈ C, Sm Mm x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact dQ x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact sm_n _ hq
      · exact sm0 (d_Ee X b x hx) hq
  have lC : C.length ≤ s + 2 * V + 3 := by
    simp only [hC, List.length_append, List.length_cons]; omega
  -- the first-pivot line
  set C0 : Cedent (RefVar V M t) := neg (derived b) :: Ee X b with hC0
  have dC0 : ∀ x ∈ C0, Sm Mm x := fun x hx => dC x (List.mem_append_right _ hx)
  have lC0 : C0.length ≤ 2 * V + 2 := by simp only [hC0, List.length_cons]; omega
  have ax := RefWPHP.Dev.P51.ax4 (φ := X.γ) (s := t) b
  have sub : (neg (enable b) :: neg (derived b) :: (List.finRange V).map fun i => pos (res b i)) ⊆
      (List.finRange V).map (fun z => pos (res b z)) ++ C0 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact List.mem_append_right _ (by simp [hC0, Ee])
    · exact List.mem_append_right _ (by simp [hC0])
    · exact List.mem_append_left _ hx
  have lax : Lt Mm (neg (enable b) :: neg (derived b) ::
      (List.finRange V).map fun i => (pos (res b i) : PKFormula (RefVar V M t))) := by
    refine lt_lit _ ?_ (by simp only [List.length_cons, List.length_map, List.length_finRange]; omega)
      hq
    intro x hx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [depth]
  have lbig : Lt Mm ((List.finRange V).map (fun z => pos (res b z)) ++ C0) := by
    refine ⟨fun x hx => ?_, by
      simp only [List.length_append, List.length_map, List.length_finRange]; omega⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
      exact sm_p _ hq
    · exact dC0 x hx
  have w1 := has_weak hρ (Or.inr ax) sub lbig lax
  have f1 : Has (Φt X) Mm ρ ((List.finRange V).map (first b) ++ C0) (V * (3 * V + 6) + 4) :=
    has_then w1 (fun σ hσ _ m => firsts X hq b C0 dC0 (by omega) σ hσ (Or.inl m) lbig) (by omega)
  set F : Cedent (RefVar V M t) := (List.finRange V).map (first b) with hF
  have dF : ∀ x ∈ F, Sm Mm x := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact sm_first b z hq
  have lF : F.length = V := by simp [hF]
  have lFC : Lt Mm (F ++ C) := by
    refine ⟨fun x hx => ?_, by simp only [List.length_append]; omega⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [dF x hx, dC x hx]
  have f2 : Has (Φt X) Mm ρ (F ++ C) (V * (3 * V + 6) + 6) := by
    refine has_then f1 (fun σ hσ _ m => has_weak hσ (Or.inl m) ?_ lFC ?_) (by omega)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_append_right _ hx)
    · refine ⟨fun x hx => ?_, by simp only [List.length_append]; omega⟩
      rcases List.mem_append.1 hx with hx | hx
      exacts [dF x hx, dC0 x hx]
  -- one pivot
  set B' : List (Fin (t + 1)) := (List.finRange (t + 1)).filter (· < b) with hB'
  have lB' : B'.length ≤ t + 1 := (List.length_filter_le _ _).trans (by simp)
  have line : ∀ z : Fin V, ∀ σ, Ok (Φt X) σ → ρ ⊆ σ →
      Ext (Φt X) Mm σ (fun τ => Av (Φt X) τ (or (nconj b z) :: C))
        ((t + 1) * (3 * V + 20) + (2 + 5 * (t + 1))) := by
    intro z σ hσ hs
    set L : Cedent (RefVar V M t) := B'.map fun b'' => pos (pt X side b b'' z) with hL
    have dL : ∀ x ∈ L, Sm Mm x := by
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      exact sm_p _ hq
    have lL : L.length ≤ t + 1 := by simpa [hL] using lB'
    set C' : Cedent (RefVar V M t) := or (nconj b z) :: C with hC'
    have dC' : ∀ x ∈ C', Sm Mm x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [sm_nc b z hq, dC x hx]
    have lC' : C'.length ≤ s + 2 * V + 4 := by simp only [hC', List.length_cons]; omega
    have all := has_all (Φ := Φt X) (M := Mm)
      (fun b'' => [or (nconj b z), neg (pt X side b b'' z), lp X side b b'']) (3 * V + 20)
      (ρ0 := σ) B' (fun b'' _ τ hτ _ => np_lp X hq (by omega) side b b'' z τ hτ) σ hσ
      (List.Subset.refl _)
    refine ext_bind all (fun τ hτ _ m => ?_)
      (Nat.add_le_add (Nat.mul_le_mul_right _ lB')
        (Nat.add_le_add_left (Nat.mul_le_mul_left 5 lL) 2))
    have a67 := RefWPHP.Dev.P51.ax67 (φ := X.γ) (s := t) (ty X side z) b
    have e : (neg (enable b) :: neg (derived b) ::
        B'.map fun B'' => pos (RefWPHP.Dev.P51.ptr (ty X side z) b B'') :
          Cedent (RefVar V M t)) = neg (enable b) :: neg (derived b) :: L := rfl
    have a67' : (neg (enable b) :: neg (derived b) :: L : Cedent (RefVar V M t)) ∈ Φt X := a67
    have sub67 : (neg (enable b) :: neg (derived b) :: L) ⊆ L ++ C' := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (by simp [Ee]))))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          List.mem_cons_self))
      · exact List.mem_append_left _ hx
    -- the base line need only be available as a weakening of the axiom
    have lLC : Lt Mm (L ++ C') := by
      refine ⟨fun x hx => ?_, by simp only [List.length_append]; omega⟩
      rcases List.mem_append.1 hx with hx | hx
      exacts [dL x hx, dC' x hx]
    have la : Lt Mm (neg (enable b) :: neg (derived b) :: L) := by
      refine ⟨fun x hx => ?_, by simp only [List.length_cons]; omega⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      exacts [sm_n _ hq, sm_n _ hq, dL x hx]
    refine ext_bind (has_weak hτ (Or.inr a67') sub67 lLC la) (fun τ1 h1 s1 m1 => ?_) le_rfl
    refine has_elim dC' L dL (by omega) τ1 h1 (Or.inl m1) (fun x hx => ?_)
    obtain ⟨b'', hb'', rfl⟩ := List.mem_map.1 hx
    have hlt : b'' < b := by simpa using (List.mem_filter.1 hb'').2
    refine ⟨[or (nconj b z), neg (pt X side b b'' z), lp X side b b''], ?_, ?_,
      Or.inl (s1 (m b'' hb''))⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [dual_pos]
      rcases hy with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hlp b'' hlt)))
    · refine ⟨fun y hy => ?_, by simp only [List.length_cons, List.length_nil]; omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      exacts [sm_nc b z hq, sm_n _ hq, sm_lp X side b b'' hq]
  have lines : ∀ σ, Ok (Φt X) σ → ρ ⊆ σ →
      Ext (Φt X) Mm σ (fun τ => ∀ z ∈ List.finRange V, Av (Φt X) τ (or (nconj b z) :: C))
        (V * ((t + 1) * (3 * V + 20) + (2 + 5 * (t + 1)))) := by
    have gen : ∀ l : List (Fin V), ∀ σ, Ok (Φt X) σ → ρ ⊆ σ →
        Ext (Φt X) Mm σ (fun τ => ∀ z ∈ l, Av (Φt X) τ (or (nconj b z) :: C))
          (l.length * ((t + 1) * (3 * V + 20) + (2 + 5 * (t + 1)))) := by
      intro l
      induction l with
      | nil => intro σ hσ _; exact ext_refl hσ (by simp) _
      | cons z l ih =>
        intro σ hσ hs
        have arith : ∀ X0 : ℕ, X0 + l.length * X0 ≤ (z :: l).length * X0 := fun X0 => by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        refine ext_bind (line z σ hσ hs) (fun σ1 h1 s1 m1 => ?_) (arith _)
        obtain ⟨E, e1, e2, e3, e4⟩ := ih σ1 h1 (List.Subset.trans hs s1)
        refine ⟨E, e1, fun w hw => ?_, e3, e4⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact av_mono m1 (List.subset_append_left _ _)
        · exact e2 w hw
    intro σ hσ hs
    simpa using gen (List.finRange V) σ hσ hs
  have el_ : Ext (Φt X) Mm ρ (fun σ => Av (Φt X) σ C)
      (V * (3 * V + 6) + 6 + V * ((t + 1) * (3 * V + 20) + (2 + 5 * (t + 1))) + 5 * V) := by
    rw [Nat.add_assoc]
    refine ext_bind f2 (fun σ hσ s1 m => ?_) le_rfl
    refine ext_bind (lines σ hσ s1) (fun τ hτ s2 m2 => ?_) le_rfl
    refine ext_mono (has_elim dC F dF (by omega) τ hτ (Or.inl (s2 m)) (fun x hx => ?_))
      (by omega)
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    refine ⟨or (nconj b z) :: C, ?_, lt_cons (sm_nc b z hq) dC (by omega), m2 z (List.mem_finRange _)⟩
    rw [dual_first]
    exact List.Subset.refl _
  have cost : V * (3 * V + 6) + 6 + V * ((t + 1) * (3 * V + 20) + (2 + 5 * (t + 1))) + 5 * V + 5 ≤ Cc := by
    have h1 : V * (3 * V + 6) ≤ B * (3 * B) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (t + 1) * (3 * V + 20) + (2 + 5 * (t + 1)) ≤ B * (8 * B) + 5 * B :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h3 : V * ((t + 1) * (3 * V + 20) + (2 + 5 * (t + 1))) ≤ B * (B * (8 * B) + 5 * B) :=
      Nat.mul_le_mul (by omega) h2
    have e1 : B * (3 * B) = 3 * B ^ 2 := by ring
    have e2 : B * (B * (8 * B) + 5 * B) = 8 * B ^ 3 + 5 * B ^ 2 := by ring
    omega
  refine ext_bind el_ (fun σ hσ _ m => ?_) cost
  have lc : Lt Mm C := ⟨dC, by omega⟩
  set Rest : Cedent (RefVar V M t) := neg (derived b) :: Qs with hRest
  have dRest : ∀ x ∈ Rest, Sm Mm x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [sm_n _ hq, dQ x hx]
  refine close_en X (b := b) hσ m lc (Rest := Rest) ?_ dRest
    (by simp only [hRest, List.length_cons]; omega) hq ?_
    ⟨dΓ, by rw [eG]; simp only [hRest, List.length_cons]; omega⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ hx
  · intro x hx
    rw [eG]
    rcases hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hx

end

end RefWPHP.Dev.L67
end
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace RefWPHP.Dev.L67
open RefWPHP PKFormula RefWPHP.Dev.Basic RefWPHP.Dev.Form RefWPHP.Dev.Size

theorem eval_and {V : Type} (a : V → Bool) (l : List (PKFormula V)) :
    eval a (and l) = true ↔ ∀ x ∈ l, eval a x = true := by
  simp [eval, List.all_eq_true]

theorem eval_or {V : Type} (a : V → Bool) (l : List (PKFormula V)) :
    eval a (or l) = true ↔ ∃ x ∈ l, eval a x = true := by
  simp [eval, List.any_eq_true]

theorem eval_dual {V : Type} (a : V → Bool) : ∀ φ : PKFormula V, eval a (dual φ) = !eval a φ
  | PKFormula.pos v => by simp [dual_pos, eval]
  | PKFormula.neg v => by simp [dual_neg, eval]
  | PKFormula.and l => by
      rw [dual_and, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, eval_or, eval_and]
      push Not
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨y, hy, by rw [eval_dual a y] at h; simpa using h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨dual y, List.mem_map.2 ⟨y, hy, rfl⟩, by rw [eval_dual a y]; simpa using h⟩
  | PKFormula.or l => by
      rw [dual_or, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, eval_or, eval_and]
      push Not
      constructor
      · intro h y hy
        have := h (dual y) (List.mem_map.2 ⟨y, hy, rfl⟩)
        rw [eval_dual a y] at this
        simpa using this
      · intro h x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [eval_dual a y]
        simpa using h y hy
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hy
    simp +arith
    omega

theorem eval_subst {V W : Type} (a : W → Bool) (σ : V → PKFormula W) :
    ∀ φ : PKFormula V, eval a (subst σ φ) = eval (fun x => eval a (σ x)) φ
  | PKFormula.pos v => by simp [subst_pos, eval]
  | PKFormula.neg v => by simp [subst_neg, eval_dual, eval]
  | PKFormula.and l => by
      have e : subst σ (and l) = and (l.map (subst σ)) := by simp [subst, List.attach_map_val]
      rw [e, Bool.eq_iff_iff, eval_and, eval_and]
      constructor
      · intro h y hy
        rw [← eval_subst a σ y]
        exact h _ (List.mem_map.2 ⟨y, hy, rfl⟩)
      · intro h x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [eval_subst a σ y]
        exact h y hy
  | PKFormula.or l => by
      have e : subst σ (or l) = or (l.map (subst σ)) := by simp [subst, List.attach_map_val]
      rw [e, Bool.eq_iff_iff, eval_or, eval_or]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ⟨y, hy, by rw [← eval_subst a σ y]; exact h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨_, List.mem_map.2 ⟨y, hy, rfl⟩, by rw [eval_subst a σ y]; exact h⟩
termination_by φ => sizeOf φ
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem hy
    simp +arith
    omega

theorem sound {V : Type} (a : V → Bool) (Φ : Set (Cedent V)) (d : ℕ) (ρ : List (Cedent V))
    (hρ : IsPKDerivation d Φ ρ) (hΦ : ∀ Γ ∈ Φ, ∃ x ∈ Γ, eval a x = true) :
    ∀ Γ ∈ ρ, ∃ x ∈ Γ, eval a x = true := by
  have key : ∀ i (h : i < ρ.length), ∃ x ∈ ρ[i], eval a x = true := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h
      have prev : ∀ Δ ∈ ρ.take i, ∃ x ∈ Δ, eval a x = true := by
        intro Δ hΔ
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hΔ
        have hj' : j < i ∧ j < ρ.length := by simpa using hj
        rw [List.getElem_take] at e
        rw [← e]
        exact ih j hj'.1 hj'.2
      have st := (hρ i h).1
      generalize ρ[i] = Γ at st ⊢
      cases st with
      | hyp _ hm => exact hΦ _ hm
      | lem v =>
        cases hv : a v
        · exact ⟨neg v, by simp, by simp [eval, hv]⟩
        · exact ⟨pos v, by simp, by simp [eval, hv]⟩
      | andI φs Γ0 hp =>
        by_cases hG : ∃ x ∈ Γ0, eval a x = true
        · obtain ⟨x, hx, e⟩ := hG
          exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
        · refine ⟨and φs, List.mem_cons_self, (eval_and _ _).2 fun φ hφ => ?_⟩
          obtain ⟨x, hx, e⟩ := prev _ (hp φ hφ)
          rcases List.mem_cons.1 hx with rfl | hx
          · exact e
          · exact absurd ⟨x, hx, e⟩ hG
      | orI φs Γ0 hp =>
        obtain ⟨x, hx, e⟩ := prev _ hp
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
        · exact ⟨or φs, List.mem_cons_self, (eval_or _ _).2 ⟨x, hx, e⟩⟩
      | weak Γ0 _ hp hsub =>
        obtain ⟨x, hx, e⟩ := prev _ hp
        exact ⟨x, hsub hx, e⟩
      | cut1 φ _ h1 h2 =>
        obtain ⟨x, hx, e⟩ := prev _ h1
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨y, hy, e'⟩ := prev _ h2
          rcases List.mem_cons.1 hy with rfl | hy
          · rw [eval_dual, e] at e'; simp at e'
          · exact ⟨y, hy, e'⟩
        · exact ⟨x, hx, e⟩
      | cutAnd φs _ h1 h2 =>
        obtain ⟨x, hx, e⟩ := prev _ h1
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨y, hy, e'⟩ := prev _ h2
          rcases List.mem_append.1 hy with hy | hy
          · exact ⟨y, hy, e'⟩
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
            rw [eval_dual, (eval_and _ _).1 e z hz] at e'
            simp at e'
        · exact ⟨x, hx, e⟩
  intro Γ hΓ
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hΓ
  rw [← e]
  exact key i hi

section
variable {v mψ V M t s : ℕ} (X : Data v mψ V M t s)

open RefVar

theorem dr89 (side : Bool) (j j' : Fin (s + 1)) (hlt : j' < j) :
    Dr X [neg (enable j), neg (RefWPHP.Dev.P51.ptr side j j'), pos (enable j')] := by
  set Γ : Cedent (RefVar v mψ s) :=
    [neg (enable j), neg (RefWPHP.Dev.P51.ptr side j j'), pos (enable j')] with hΓ
  have h0 : ∀ x ∈ Γ, depth x = 0 := by
    intro x hx
    simp only [hΓ, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [depth]
  have lΓ : Γ.length ≤ s + mψ + v + 6 := by simp [hΓ]
  have hsp : sg X (RefWPHP.Dev.P51.ptr side j j') =
      (match tb (t := t) j, tb (t := t) j' with
        | some b, some b' => lp X side b b' | _, _ => or []) := by cases side <;> rfl
  cases hj : tb (t := t) j with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (enable j), by simp [hΓ], ?_⟩)
    rw [subst_neg]; simp only [sg, hj]; exact dual_bot'
  | some b =>
  cases hj' : tb (t := t) j' with
  | none =>
    refine dr_top X h0 lΓ (List.mem_map.2 ⟨neg (RefWPHP.Dev.P51.ptr side j j'), by simp [hΓ], ?_⟩)
    rw [subst_neg, hsp, hj, hj']; exact dual_bot'
  | some b' =>
  intro ρ hρ
  have hb : b' < b := tb_lt hlt hj hj' X.ts
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have dΓ := d_map X Γ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  have lEe := Ee_len X b
  have dEe : ∀ x ∈ Ee X b, Sm Mm x := sm_list (d_Ee X b) hq
  set DP : PKFormula (RefVar V M t) :=
    and ((List.finRange V).map fun z => or (npconj X side b b' z)) with hDP
  have dDP : Sm Mm DP := sm_DP X side b b' hq
  set EN : PKFormula (RefVar V M t) := and (enc X b') with hEN
  have dEN : Sm Mm EN := sm_enc X b' hq
  have lenc : (enc X b').length ≤ 2 * V + 1 := by
    have := satL_len X
    simp only [enc, List.length_cons, List.length_map]; omega
  have dR2 : ∀ x ∈ EN :: Ee X b, Sm Mm x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [dEN, dEe x hx]
  have one : ∀ z : Fin V, ∀ σ, Ok (Φt X) σ → ρ ⊆ σ →
      Has (Φt X) Mm σ (or (npconj X side b b' z) :: EN :: Ee X b) (10 * V + 10) := by
    intro z σ hσ _
    set R : Cedent (RefVar V M t) := npconj X side b b' z ++ Ee X b with hR
    have dR : ∀ x ∈ R, Sm Mm x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      exacts [sm0 (d_npconj X side b b' z x hx) hq, dEe x hx]
    have lnp := npconj_len X side b b' z
    have lR : R.length ≤ 3 * V + 3 := by simp only [hR, List.length_append]; omega
    have nptr : (neg (pt X side b b' z) : PKFormula (RefVar V M t)) ∈ R :=
      List.mem_append_left _ (by simp [npconj])
    have nres : (neg (res b z) : PKFormula (RefVar V M t)) ∈ R :=
      List.mem_append_left _ (by simp [npconj, nconj])
    have nen : (neg (enable b) : PKFormula (RefVar V M t)) ∈ R :=
      List.mem_append_right _ (by simp [Ee])
    have prem : ∀ x ∈ enc X b', ∀ τ, Ok (Φt X) τ → σ ⊆ τ → Has (Φt X) Mm τ (x :: R) 2 := by
      intro x hx τ hτ _
      have sx : Sm Mm x := sm0 (d_enc X b' x hx) hq
      have lx : Lt Mm (x :: R) := lt_cons sx dR (by omega)
      rcases List.mem_cons.1 hx with rfl | hx
      · have ax := RefWPHP.Dev.P51.ax89 (φ := X.γ) (side := ty X side z) (B := b) (B' := b') hb
        refine has_weak hτ (Or.inr ax) ?_ lx (lt_lit _ (lits0 _ (by simp))
          (by simp only [List.length_cons, List.length_nil]; omega) hq)
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ nen
        · exact List.mem_cons_of_mem _ nptr
        · exact List.mem_cons_self
      · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hx
        have hr := (mem_satL X ℓ).1 hℓ
        have hne : ℓ ≠ (z, ty X side z) := by
          intro e
          subst e
          simp only [ty] at hr
          cases h : X.rz z with
          | none => rw [h] at hr; simp at hr
          | some β => rw [h] at hr; simp at hr
        have ax := RefWPHP.Dev.P51.ax12 (φ := X.γ) (side := ty X side z) (B := b) (B' := b')
          (i := z) (ℓ := ℓ) hb hne
        refine has_weak hτ (Or.inr ax) ?_ lx (lt_lit _ (lits0 _ (by simp))
          (by simp only [List.length_cons, List.length_nil]; omega) hq)
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ nen
        · exact List.mem_cons_of_mem _ nres
        · exact List.mem_cons_of_mem _ nptr
        · exact List.mem_cons_self
        · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
          exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨ℓ, hℓ, rfl⟩)
    have all := has_all (Φ := Φt X) (M := Mm) (fun x => x :: R) 2 (ρ0 := σ) (enc X b')
      prem σ hσ (List.Subset.refl _)
    have intro_ : Has (Φt X) Mm σ (EN :: R) ((2 * V + 1) * 2 + 1) := by
      refine ext_bind all (fun τ hτ _ m => ?_)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ lenc) 1)
      exact has_step hτ (PKStep.andI _ _ m) (lt_cons dEN dR (by omega))
    refine has_then intro_ (fun τ hτ _ m => ?_)
      (show (2 * V + 1) * 2 + 1 + 3 ≤ 10 * V + 10 by omega)
    refine has_or (Φ := Φt X) (M := Mm) (R := EN :: Ee X b) (l := npconj X side b b' z) hτ
      (Or.inl m) (lt_cons dEN dR (by omega)) ?_ dR2 (sm_np X side b b' z hq)
      (by simp only [List.length_cons]; omega)
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_append_left _ List.mem_cons_self
    · rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_right _ hy
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hy)
  have all := has_all (Φ := Φt X) (M := Mm)
    (fun z => or (npconj X side b b' z) :: EN :: Ee X b) (10 * V + 10) (ρ0 := ρ) (List.finRange V)
    (fun z _ σ hσ hs => one z σ hσ hs) ρ hρ (List.Subset.refl _)
  rw [List.length_finRange] at all
  have top : Has (Φt X) Mm ρ (DP :: EN :: Ee X b) (V * (10 * V + 10) + 1) := by
    refine ext_bind all (fun τ hτ _ m => ?_) le_rfl
    refine has_step hτ (PKStep.andI _ _ (fun x hx => ?_)) (lt_cons dDP dR2
      (by simp only [List.length_cons]; omega))
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact m z hz
  have eG : Γ.map (subst (sg X)) = [or (Ee X b), DP, EN] := by
    simp only [hΓ, List.map_cons, List.map_nil, subst_neg, subst_pos, hsp, hj, hj']
    simp only [sg, hj, hj', dual_enc, dual_lp]
    simp only [hDP, hEN]
  have cost : V * (10 * V + 10) + 1 + 5 ≤ Cc := by
    have h1 : V * (10 * V + 10) ≤ B * (10 * B) := Nat.mul_le_mul (by omega) (by omega)
    have e : B * (10 * B) = 10 * B ^ 2 := by ring
    omega
  refine has_then top (fun σ hσ _ m => ?_) cost
  have two : ∀ x ∈ ([DP, EN] : Cedent (RefVar V M t)), Sm Mm x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [dDP, dEN]
  refine close_en X (b := b) hσ (Or.inl m) (lt_cons dDP dR2 (by simp only [List.length_cons]; omega))
    (Rest := [DP, EN]) ?_ two (by simp only [List.length_cons, List.length_nil]; omega) hq ?_
    ⟨dΓ, by rw [eG]; simp only [List.length_cons, List.length_nil]; omega⟩
  · intro x hx
    simpa using hx
  · intro x hx
    rw [eG]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    exact hx

theorem dr10 (ℓ : Lit v) : Dr X [neg (lit (Fin.last s) ℓ)] := by
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have h0 : ∀ x ∈ ([neg (lit (Fin.last s) ℓ)] : Cedent (RefVar v mψ s)), depth x = 0 := by
    simp [depth]
  have dΓ := d_map X _ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  have eG : ([neg (lit (Fin.last s) ℓ)] : Cedent (RefVar v mψ s)).map (subst (sg X)) =
      [neg (lit (Fin.last t) (el X ℓ))] := by
    simp only [List.map_cons, List.map_nil, subst_neg, sg, tb_last X.ts, dual_pos]
  have ax := RefWPHP.Dev.P51.ax10 (φ := X.γ) (s := t) (el X ℓ)
  have l1 : Lt Mm ([neg (lit (Fin.last t) (el X ℓ))] : Cedent (RefVar V M t)) :=
    lt_lit _ (lits0 _ (by simp)) (by simp only [List.length_cons, List.length_nil]; omega) hq
  rw [eG]
  exact ext_mono (has_step hρ (PKStep.hyp _ ax) l1) (by omega)

theorem dr11 : Dr X [pos (enable (Fin.last s))] := by
  intro ρ hρ
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  have hq := N.q
  have h0 : ∀ x ∈ ([pos (enable (Fin.last s))] : Cedent (RefVar v mψ s)), depth x = 0 := by
    simp [depth]
  have dΓ := d_map X _ h0 hq
  obtain ⟨nB, nM, nC, p2, p3, p4⟩ := N
  generalize Mx v mψ V M t s = Mm at nM hq dΓ ⊢
  generalize Big v mψ V M t s = B at nB nM nC p2 p3 p4
  generalize Cn v mψ V M t s = Cc at nC ⊢
  have q1 := q_lin hq
  have eG : ([pos (enable (Fin.last s))] : Cedent (RefVar v mψ s)).map (subst (sg X)) =
      [and (enc X (Fin.last t))] := by
    simp only [List.map_cons, List.map_nil, subst_pos, sg, tb_last X.ts]
  have lenc : (enc X (Fin.last t)).length ≤ 2 * V + 1 := by
    have := satL_len X
    simp only [enc, List.length_cons, List.length_map]; omega
  have prem : ∀ x ∈ enc X (Fin.last t), ∀ τ, Ok (Φt X) τ → ρ ⊆ τ → Has (Φt X) Mm τ [x] 1 := by
    intro x hx τ hτ _
    have lx : Lt Mm [x] := lt_lit _ (by
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact d_enc X _ _ hx) (by simp only [List.length_cons, List.length_nil]; omega) hq
    rcases List.mem_cons.1 hx with rfl | hx
    · exact has_step hτ (PKStep.hyp _ (RefWPHP.Dev.P51.ax11 (φ := X.γ) (s := t))) lx
    · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.1 hx
      exact has_step hτ (PKStep.hyp _ (RefWPHP.Dev.P51.ax10 (φ := X.γ) (s := t) ℓ)) lx
  have all := has_all (Φ := Φt X) (M := Mm) (fun x => [x]) 1 (ρ0 := ρ) (enc X (Fin.last t))
    prem ρ hρ (List.Subset.refl _)
  rw [eG]
  refine ext_bind all (fun τ hτ _ m => ?_) (show (enc X (Fin.last t)).length * 1 + 1 ≤ Cc by omega)
  refine has_step hτ (PKStep.andI _ _ m) ⟨?_, by simp only [List.length_cons, List.length_nil]; omega⟩
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact sm_enc X _ hq

theorem axioms : ∀ Γ ∈ refCNF X.ψ s, Dr X Γ := by
  intro Γ hΓ
  rcases hΓ with ⟨B, B', i, ℓ, h, hℓ, rfl⟩ | ⟨B, B', i, ℓ, h, hℓ, rfl⟩ |
    ⟨B, A, ℓ, hℓ, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, B', h, rfl⟩ |
    ⟨B, B', h, rfl⟩ | ⟨ℓ, rfl⟩ | rfl
  · exact dr12 X true B B' i ℓ h hℓ
  · exact dr12 X false B B' i ℓ h hℓ
  · exact dr3 X B A ℓ hℓ
  · exact dr4 X B
  · exact dr5 X B
  · exact dr67 X true B
  · exact dr67 X false B
  · exact dr89 X true B B' h
  · exact dr89 X false B B' h
  · exact dr10 X ℓ
  · exact dr11 X

theorem all_derived : ∃ ρ : List (Cedent (RefVar V M t)),
    IsPKDerivation 2 (refCNF X.γ t) ρ ∧ (∀ Γ ∈ refCNF X.ψ s, Γ.map (subst (sg X)) ∈ ρ) ∧
      derivSize ρ ≤ (Big v mψ V M t s) ^ 24 := by
  classical
  have N := nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)
  set B := Big v mψ V M t s with hB
  have nB : v + mψ + V + M + t + s + 4 ≤ B := N.hB
  have h4 : 4 ≤ B := by omega
  set l := (RefWPHP.Dev.L31.cands X.ψ s).toList.filter (fun Γ => decide (Γ ∈ refCNF X.ψ s)) with hl
  have S : RefWPHP.Dev.L31.Setup B v mψ 0 0 s :=
    ⟨⟨h4, by omega, by omega, by omega, by simp; omega⟩, by omega, by omega⟩
  have llen : l.length ≤ B ^ 7 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [Finset.length_toList]
    exact RefWPHP.Dev.L31.cands_card S X.ψ
  have ok0 : Ok (Φt X) [] := fun i h => by simp at h
  have all := has_all (Φ := Φt X) (M := Mx v mψ V M t s) (fun Γ => Γ.map (subst (sg X)))
    (Cn v mψ V M t s) (ρ0 := []) l (fun Γ hΓ σ hσ _ => by
      have := (List.mem_filter.1 hΓ).2
      exact axioms X Γ (by simpa using this) σ hσ) [] ok0 (List.Subset.refl _)
  obtain ⟨E, e1, e2, e3, e4⟩ := all
  rw [List.nil_append] at e1 e2
  refine ⟨E, e1, fun Γ hΓ => e2 Γ ?_, ?_⟩
  · refine List.mem_filter.2 ⟨Finset.mem_toList.2 (RefWPHP.Dev.L31.refCNF_sub X.ψ s Γ hΓ), ?_⟩
    simpa using hΓ
  · set Mm := Mx v mψ V M t s with hMm
    have line : ∀ Δ ∈ E, 1 + (Δ.map PKFormula.size).sum ≤ 1 + Mm * Mm := by
      intro Δ hΔ
      have := e4 Δ hΔ
      have h := size_sum Δ (b := Mm) (a := Mm) (fun x hx => (this.1 x hx).2) this.2
      omega
    have h1 : derivSize E ≤ E.length * (1 + Mm * Mm) := by
      unfold derivSize
      have := List.sum_le_card_nsmul (E.map fun Γ => 1 + (Γ.map PKFormula.size).sum)
        (1 + Mm * Mm) (by
          intro z hz
          obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.1 hz
          exact line Δ hΔ)
      simpa using this
    have h2 : E.length ≤ B ^ 7 * (200 * B ^ 4) :=
      e3.trans (Nat.mul_le_mul llen le_rfl)
    have hMm' : Mm = 20 * B ^ 2 := rfl
    have h3 : 1 + Mm * Mm ≤ 401 * B ^ 4 := by
      have e : Mm * Mm = 400 * B ^ 4 := by rw [hMm']; ring
      have : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ (by omega)
      omega
    refine h1.trans ((Nat.mul_le_mul h2 h3).trans ?_)
    have e : B ^ 7 * (200 * B ^ 4) * (401 * B ^ 4) = 80200 * B ^ 15 := by ring
    have h9 : 80200 ≤ B ^ 9 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left h4 9)
    rw [e, show (24 : ℕ) = 9 + 15 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ h9

theorem unsat_transfer
    (h : ∀ w : RefVar v mψ s → Bool, ∃ Γ ∈ refCNF X.ψ s, ∀ χ ∈ Γ, eval w χ = false) :
    ∀ a : RefVar V M t → Bool, ∃ Γ ∈ refCNF X.γ t, ∀ χ ∈ Γ, eval a χ = false := by
  intro a
  by_contra hc
  push Not at hc
  obtain ⟨ρ, d1, d2, _⟩ := all_derived X
  obtain ⟨Γ, hΓ, hf⟩ := h (fun x => eval a (sg X x))
  have := sound a (refCNF X.γ t) 2 ρ d1 (fun Δ hΔ => by
    obtain ⟨χ, hχ, e⟩ := hc Δ hΔ
    exact ⟨χ, hχ, by simpa using e⟩) _ (d2 Γ hΓ)
  obtain ⟨χ, hχ, e⟩ := this
  obtain ⟨χ0, h0, rfl⟩ := List.mem_map.1 hχ
  rw [eval_subst, hf χ0 h0] at e
  simp at e

theorem refute_transfer : ∃ c₀ : ℕ, ∀ {v mψ V M t s : ℕ} (X : Data v mψ V M t s) (d T : ℕ),
    (∃ ρ : List (Cedent (RefVar v mψ s)), IsPKRefutation d (refCNF X.ψ s) ρ ∧ derivSize ρ ≤ T) →
    ∃ ρ' : List (Cedent (RefVar V M t)), IsPKRefutation (d + 2) (refCNF X.γ t) ρ' ∧
      derivSize ρ' ≤ (Big v mψ V M t s) ^ 24 +
        T * (20 * (Big v mψ V M t s) ^ 2 + 2) ^ c₀ := by
  obtain ⟨c₀, h⟩ := RefWPHP.eq_3_39
  refine ⟨c₀, fun {v mψ V M t s} X d T href => ?_⟩
  have hq := (nums (v := v) (mψ := mψ) (V := V) (M := M) (t := t) (s := s)).q
  obtain ⟨ρ, d1, d2, d3⟩ := all_derived X
  exact h (refCNF X.ψ s) (refCNF X.γ t) (sg X) d (Mx v mψ V M t s) T
    ((Big v mψ V M t s) ^ 24) (fun x => (d_sg X x hq).1) (fun x => (d_sg X x hq).2) href
    ⟨ρ, fun i hi => ⟨(d1 i hi).1, fun φ hφ => ((d1 i hi).2 φ hφ).trans (by omega)⟩, d2, d3⟩

end

end RefWPHP.Dev.L67
end
end

section
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace RefWPHP.Dev.T67
open RefWPHP PKFormula RefWPHP.Supplement RefWPHP.Dev.L67

/-! ### polynomially bounded functions -/

def Pb (f : ℕ → ℕ) : Prop := ∃ E n₀ : ℕ, ∀ n ≥ n₀, f n ≤ n ^ E

theorem pb_mono {f g : ℕ → ℕ} (hg : Pb g) (h : ∃ n₀, ∀ n ≥ n₀, f n ≤ g n) : Pb f := by
  obtain ⟨E, n₀, hg⟩ := hg
  obtain ⟨n₁, h⟩ := h
  exact ⟨E, max n₀ n₁, fun n hn =>
    (h n (le_of_max_le_right hn)).trans (hg n (le_of_max_le_left hn))⟩

theorem pb_const (c : ℕ) : Pb fun _ => c := by
  refine ⟨c, 2, fun n hn => ?_⟩
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hn c)

theorem pb_id : Pb fun n => n := ⟨1, 0, fun n _ => by simp⟩

theorem pb_mul {f g : ℕ → ℕ} (hf : Pb f) (hg : Pb g) : Pb fun n => f n * g n := by
  obtain ⟨E, n₀, hf⟩ := hf
  obtain ⟨F, n₁, hg⟩ := hg
  refine ⟨E + F, max n₀ n₁, fun n hn => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hf n (le_of_max_le_left hn)) (hg n (le_of_max_le_right hn))

theorem pb_add {f g : ℕ → ℕ} (hf : Pb f) (hg : Pb g) : Pb fun n => f n + g n := by
  obtain ⟨E, n₀, hf⟩ := hf
  obtain ⟨F, n₁, hg⟩ := hg
  refine ⟨max E F + 1, max (max n₀ n₁) 2, fun n hn => ?_⟩
  have h0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have a := (hf n h0).trans (Nat.pow_le_pow_right (by omega) (le_max_left E F))
  have b := (hg n h1).trans (Nat.pow_le_pow_right (by omega) (le_max_right E F))
  have : 2 * n ^ max E F ≤ n ^ (max E F + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ h2
  show f n + g n ≤ n ^ (max E F + 1)
  omega

theorem pb_pow {f : ℕ → ℕ} (hf : Pb f) (k : ℕ) : Pb fun n => f n ^ k := by
  induction k with
  | zero => simpa using pb_const 1
  | succ k ih => simpa [pow_succ] using pb_mul ih hf

/-! ### the growth of `clog` -/

theorem sq_le_two_pow : ∀ L : ℕ, 7 ≤ L → L * L ≤ 2 ^ (L - 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have e : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : (L + 1) * (L + 1) ≤ 2 * (L * L) := by nlinarith
    omega

theorem clog_small (A B : ℕ) : ∃ n₀, ∀ n ≥ n₀, A + B * Nat.clog 2 n ≤ n := by
  set K := max 7 (A + B + 1) with hK
  refine ⟨2 ^ K + 1, fun n hn => ?_⟩
  set L := Nat.clog 2 n with hL
  have hKL : K < L := by
    rw [hL, Nat.lt_clog_iff_pow_lt (by norm_num)]
    omega
  have h7 : 7 ≤ L := by omega
  have hn2 : 1 < n := by
    have := Nat.one_le_two_pow (n := K)
    omega
  have h1 : 2 ^ (L - 1) < n := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn2
    simpa [Nat.pred_eq_sub_one, ← hL] using this
  have h2 := sq_le_two_pow L h7
  have h3 : A + B * L ≤ L * L := by
    have : (A + B + 1) * L ≤ L * L := Nat.mul_le_mul_right _ (by omega)
    have e : (A + B + 1) * L = A * L + B * L + L := by ring
    have : A ≤ A * L := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

/-! ### the formulas `γ_n` -/

section
variable (v m : ℕ → ℕ) (ψ : (N : ℕ) → Fin (m N) → Finset (Lit (v N)))

def Wd (n : ℕ) : ℕ := (Finset.range (n + 1)).sup v

theorem le_Wd {n M : ℕ} (h : M ≤ n) : v M ≤ Wd v n :=
  Finset.le_sup (Finset.mem_range.2 (by omega))

def Vn (n : ℕ) : ℕ := (n + 1) + Wd v n

abbrev Ix (n : ℕ) : Type := Option (Σ M : Fin (n + 1), Fin (m M.val))

def Mc (n : ℕ) : ℕ := Fintype.card (Ix m n)

def yv {n : ℕ} (M : Fin (n + 1)) : Fin (Vn v n) := Fin.castAdd (Wd v n) M

def xv {n : ℕ} (M : Fin (n + 1)) (i : Fin (v M.val)) : Fin (Vn v n) :=
  Fin.natAdd (n + 1) ⟨i.val, lt_of_lt_of_le i.isLt (le_Wd v (by omega))⟩

def cl (n : ℕ) : Ix m n → Finset (Lit (Vn v n))
  | none => Finset.univ.image fun M : Fin (n + 1) => (yv v M, true)
  | some ⟨M, C⟩ => insert (yv v M, false) ((ψ M.val C).image fun ℓ => (xv v M ℓ.1, ℓ.2))

def gam (n : ℕ) : Fin (Mc m n) → Finset (Lit (Vn v n)) :=
  fun A => cl v m ψ n ((Fintype.equivFin (Ix m n)).symm A)

theorem gam_unsat (h : ∀ N, Unsat (ψ N)) (n : ℕ) : Unsat (gam v m ψ n) := by
  intro a
  have key : ∃ o : Ix m n, ∀ ℓ ∈ cl v m ψ n o, a ℓ.1 ≠ ℓ.2 := by
    by_cases hy : ∃ M : Fin (n + 1), a (yv v M) = true
    · obtain ⟨M, hM⟩ := hy
      obtain ⟨C, hC⟩ := h M.val fun i => a (xv v M i)
      refine ⟨some ⟨M, C⟩, fun ℓ hℓ => ?_⟩
      rcases Finset.mem_insert.1 hℓ with rfl | hℓ
      · simp [hM]
      · obtain ⟨ℓ0, h0, rfl⟩ := Finset.mem_image.1 hℓ
        exact hC ℓ0 h0
    · refine ⟨none, fun ℓ hℓ => ?_⟩
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.1 hℓ
      intro e
      exact hy ⟨M, e⟩
  obtain ⟨o, ho⟩ := key
  refine ⟨Fintype.equivFin (Ix m n) o, ?_⟩
  simpa [gam] using ho

/-- the restriction which leaves exactly `ψ_N` inside `γ_n`. -/
def rz {n : ℕ} (N : ℕ) : Fin (Vn v n) → Option Bool :=
  Fin.addCases (fun M : Fin (n + 1) => some (decide (M.val = N)))
    (fun i : Fin (Wd v n) => if i.val < v N then none else some false)

def data (n N s t : ℕ) (hN : N ≤ n) (hv : 0 < v N) (ts : t ≤ s) :
    Data (v N) (m N) (Vn v n) (Mc m n) t s where
  ψ := ψ N
  γ := gam v m ψ n
  emb := xv v (⟨N, by omega⟩ : Fin (n + 1))
  rz := rz v N
  idx A := Fintype.equivFin (Ix m n) (some ⟨⟨N, by omega⟩, A⟩)
  i0 := ⟨0, hv⟩
  emb_inj a b e := by
    have := congrArg Fin.val e
    simp only [xv, Fin.val_natAdd] at this
    exact Fin.ext (Nat.add_left_cancel this)
  rz_none z := by
    refine Fin.addCases (m := n + 1) (n := Wd v n) (fun M => ?_) (fun i => ?_) z
    · simp only [rz, Fin.addCases_left, reduceCtorEq, false_iff, not_exists]
      intro j e
      have := congrArg Fin.val e
      simp only [xv, Fin.val_natAdd, Fin.val_castAdd] at this
      have := M.isLt
      omega
    · simp only [rz, Fin.addCases_right]
      constructor
      · intro h
        split_ifs at h with c
        exact ⟨⟨i.val, c⟩, rfl⟩
      · rintro ⟨j, e⟩
        have := congrArg Fin.val e
        simp only [xv, Fin.val_natAdd] at this
        have h2 : j.val < v N := j.isLt
        rw [if_pos (by omega)]
  idx_ok A ℓ hℓ := by
    simp only [gam, Equiv.symm_apply_apply, cl]
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨ℓ, hℓ, rfl⟩)
  sat A' hA := by
    unfold gam
    cases h : (Fintype.equivFin (Ix m n)).symm A' with
    | none =>
      refine ⟨(yv v (⟨N, by omega⟩ : Fin (n + 1)), true), ?_, ?_⟩
      · exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
      · simp only [rz, yv]
        rw [Fin.addCases_left]
        simp
    | some p =>
      obtain ⟨M, C⟩ := p
      refine ⟨(yv v M, false), Finset.mem_insert_self _ _, ?_⟩
      have hM : M.val ≠ N := by
        intro e
        obtain ⟨M, hM⟩ := M
        simp only at e
        subst e
        refine hA C ?_
        rw [← h]
        exact (Fintype.equivFin (Ix m n)).apply_symm_apply A'
      simp only [rz, yv]
      rw [Fin.addCases_left]
      simp [hM]
  ts := ts

end

theorem of_leaf (leaf : ∃ (v m : ℕ → ℕ) (ψ : (N : ℕ) → Fin (m N) → Finset (Lit (v N))) (δ : ℝ),
      0 < δ ∧ (∀ N, 0 < v N) ∧ (∀ N, Unsat (ψ N)) ∧
      (∃ a : ℕ, ∀ N, v N ≤ (N + 2) ^ a ∧ m N ≤ (N + 2) ^ a) ∧
      (∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ w : RefVar (v N) (m N) ⌊(2 : ℝ) ^ (δ * N)⌋₊ → Bool,
        ∃ Γ ∈ refCNF (ψ N) ⌊(2 : ℝ) ^ (δ * N)⌋₊, ∀ χ ∈ Γ, PKFormula.eval w χ = false) ∧
      ∃ c : ℕ, ∀ d : ℕ,
        (∃ e m₀ : ℕ, ∀ k ≥ m₀, ∃ ρ : List (Cedent (Fin (k ^ 2) × Fin k)),
          IsPKRefutation d (phpCNF (k ^ 2) k) ρ ∧ derivSize ρ ≤ k ^ e) →
        ∃ e N₀ : ℕ, ∀ N ≥ N₀,
          ∃ ρ : List (Cedent (RefVar (v N) (m N) ⌊(2 : ℝ) ^ (δ * N)⌋₊)),
            IsPKRefutation (d + c) (refCNF (ψ N) ⌊(2 : ℝ) ^ (δ * N)⌋₊) ρ ∧
              derivSize ρ ≤ 2 ^ (e * N)) :
    ∃ (N M : ℕ → ℕ) (γ : (n : ℕ) → Fin (M n) → Finset (Lit (N n))),
    (∀ n, Unsat (γ n)) ∧ (∃ a : ℕ, ∀ n, N n ≤ (n + 2) ^ a ∧ M n ≤ (n + 2) ^ a) ∧
    (∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v : RefVar (N n) (M n) (n ^ k) → Bool,
      ∃ Γ ∈ refCNF (γ n) (n ^ k), ∀ ψ ∈ Γ, PKFormula.eval v ψ = false) ∧
    ∃ c : ℕ, ∀ k d : ℕ,
      (∃ e m₀ : ℕ, ∀ m ≥ m₀, ∃ ρ : List (Cedent (Fin (m ^ 2) × Fin m)),
        IsPKRefutation d (phpCNF (m ^ 2) m) ρ ∧ derivSize ρ ≤ m ^ e) →
      ∃ e' n₀ : ℕ, ∀ n ≥ n₀, ∃ ρ : List (Cedent (RefVar (N n) (M n) (n ^ k))),
        IsPKRefutation (d + c) (refCNF (γ n) (n ^ k)) ρ ∧ derivSize ρ ≤ n ^ e' := by
  obtain ⟨v, m, ψ, δ, hδ, hv, hu, ⟨a, ha⟩, ⟨N0, hN0⟩, ⟨c, hc⟩⟩ := leaf
  obtain ⟨c₀, htr⟩ := refute_transfer
  -- sizes of γ
  have hW : ∀ n, Wd v n ≤ (n + 2) ^ a := fun n => by
    refine Finset.sup_le fun M hM => (ha M).1.trans (Nat.pow_le_pow_left ?_ _)
    have := Finset.mem_range.1 hM
    omega
  have hV : ∀ n, Vn v n ≤ (n + 2) ^ (a + 2) := fun n => by
    have h1 := hW n
    have h2 : 1 ≤ (n + 2) ^ a := Nat.one_le_pow _ _ (by omega)
    have h3 : (n + 2) ^ (a + 2) = (n + 2) ^ a * ((n + 2) * (n + 2)) := by ring
    have h4 : (n + 2) ^ a * (n + 2 + 2) ≤ (n + 2) ^ a * ((n + 2) * (n + 2)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h5 : n + 1 ≤ (n + 2) ^ a * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h6 : (n + 2) ^ a * (n + 1) + (n + 2) ^ a ≤ (n + 2) ^ a * (n + 2 + 2) := by
      have e : (n + 2) ^ a * (n + 1) + (n + 2) ^ a = (n + 2) ^ a * (n + 2) := by ring
      rw [e]; exact Nat.mul_le_mul_left _ (by omega)
    unfold Vn
    omega
  have hMc : ∀ n, Mc m n ≤ (n + 2) ^ (a + 2) := fun n => by
    have e : Mc m n = (∑ M : Fin (n + 1), m M.val) + 1 := by
      unfold Mc
      rw [Fintype.card_option, Fintype.card_sigma]
      simp
    have h1 : (∑ M : Fin (n + 1), m M.val) ≤ (n + 1) * (n + 2) ^ a := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (n + 1))) (fun M => m M.val)
        ((n + 2) ^ a) (fun M _ => (ha M.val).2.trans (Nat.pow_le_pow_left (by omega) _))
      simpa using this
    have h2 : 1 ≤ (n + 2) ^ a := Nat.one_le_pow _ _ (by omega)
    have h3 : (n + 2) ^ (a + 2) = (n + 2) ^ a * ((n + 2) * (n + 2)) := by ring
    have h4 : (n + 1) * (n + 2) ^ a + (n + 2) ^ a = (n + 2) ^ a * (n + 2) := by ring
    have h5 : (n + 2) ^ a * (n + 2) ≤ (n + 2) ^ a * ((n + 2) * (n + 2)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    omega
  set q : ℕ → ℕ := fun k => ⌈(k : ℝ) / δ⌉₊ with hq
  set sN : ℕ → ℕ := fun N => ⌊(2 : ℝ) ^ (δ * (N : ℝ))⌋₊ with hsN
  -- `n ^ k ≤ s N` for the chosen `N`
  have big : ∀ (k n N : ℕ), q k * Nat.clog 2 n ≤ N → n ^ k ≤ sN N := by
    intro k n N h
    refine Nat.le_floor ?_
    have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have h2 : n ^ k ≤ 2 ^ (Nat.clog 2 n * k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h1 k
    have h3 : ((Nat.clog 2 n * k : ℕ) : ℝ) ≤ δ * (N : ℝ) := by
      have a1 : (k : ℝ) / δ ≤ q k := Nat.le_ceil _
      have a2 : (k : ℝ) ≤ δ * q k := by
        rw [div_le_iff₀ hδ] at a1; linarith
      have a3 : (q k : ℝ) * (Nat.clog 2 n : ℝ) ≤ N := by exact_mod_cast h
      have a4 : (k : ℝ) * (Nat.clog 2 n : ℝ) ≤ δ * q k * (Nat.clog 2 n : ℝ) :=
        mul_le_mul_of_nonneg_right a2 (Nat.cast_nonneg _)
      have a5 : δ * ((q k : ℝ) * (Nat.clog 2 n : ℝ)) ≤ δ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left a3 hδ.le
      push_cast
      nlinarith
    calc ((n ^ k : ℕ) : ℝ) ≤ ((2 ^ (Nat.clog 2 n * k) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ ((Nat.clog 2 n * k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ (2 : ℝ) ^ (δ * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  have sbound : ∀ N, sN N ≤ 2 ^ (⌈δ⌉₊ * N) := by
    intro N
    refine Nat.floor_le_of_le ?_
    have : δ * (N : ℝ) ≤ ((⌈δ⌉₊ * N : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    calc (2 : ℝ) ^ (δ * (N : ℝ)) ≤ (2 : ℝ) ^ ((⌈δ⌉₊ * N : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      _ = ((2 ^ (⌈δ⌉₊ * N) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
  refine ⟨Vn v, Mc m, gam v m ψ, gam_unsat v m ψ hu, ⟨a + 2, fun n => ⟨hV n, hMc n⟩⟩, ?_, c + 2, ?_⟩
  · intro k
    obtain ⟨n₁, h1⟩ := clog_small N0 (q k)
    refine ⟨n₁, fun n hn => ?_⟩
    set N := N0 + q k * Nat.clog 2 n with hN
    have hNn : N ≤ n := h1 n hn
    have ts : n ^ k ≤ sN N := big k n N (by omega)
    exact unsat_transfer (data v m ψ n N (sN N) (n ^ k) hNn (hv N) ts) (hN0 N (by omega))
  · intro k d hphp
    obtain ⟨e, N1, href⟩ := hc d hphp
    set N2 := max N0 N1 with hN2
    obtain ⟨n₁, h1⟩ := clog_small N2 (q k)
    set Nf : ℕ → ℕ := fun n => N2 + q k * Nat.clog 2 n with hNf
    set B : ℕ → ℕ := fun n =>
      Big (v (Nf n)) (m (Nf n)) (Vn v n) (Mc m n) (n ^ k) (sN (Nf n)) with hB
    set F : ℕ → ℕ := fun n => B n ^ 24 + 2 ^ (e * Nf n) * (20 * B n ^ 2 + 2) ^ c₀ with hF
    -- `2 ^ (K * N)` is polynomially bounded
    have p2 : ∀ K : ℕ, Pb fun n => 2 ^ (K * Nf n) := by
      intro K
      refine pb_mono (g := fun n => 2 ^ (K * N2) * (2 * n) ^ (q k * K))
        (pb_mul (pb_const _) (pb_pow (pb_mul (pb_const 2) pb_id) _)) ⟨2, fun n hn => ?_⟩
      have h2 : 2 ^ Nat.clog 2 n ≤ 2 * n := by
        have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
        have hp : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
        have e : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one]; congr 1; omega
        omega
      have e1 : K * Nf n = K * N2 + Nat.clog 2 n * (q k * K) := by
        simp only [hNf]; ring
      rw [e1, pow_add, pow_mul 2 (Nat.clog 2 n)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    have psh : ∀ E : ℕ, Pb fun n => (n + 2) ^ E := fun E => pb_pow (pb_add pb_id (pb_const 2)) E
    have pB : Pb B := by
      have pv : Pb fun n => v (Nf n) :=
        pb_mono (psh a) ⟨n₁, fun n hn => (ha _).1.trans (Nat.pow_le_pow_left (by
          have := h1 n hn; simp only [hNf]; omega) _)⟩
      have pm : Pb fun n => m (Nf n) :=
        pb_mono (psh a) ⟨n₁, fun n hn => (ha _).2.trans (Nat.pow_le_pow_left (by
          have := h1 n hn; simp only [hNf]; omega) _)⟩
      have pV : Pb fun n => Vn v n := pb_mono (psh (a + 2)) ⟨0, fun n _ => hV n⟩
      have pM : Pb fun n => Mc m n := pb_mono (psh (a + 2)) ⟨0, fun n _ => hMc n⟩
      have ps : Pb fun n => sN (Nf n) := pb_mono (p2 ⌈δ⌉₊) ⟨0, fun n _ => sbound _⟩
      exact pb_add (pb_add (pb_add (pb_add (pb_add (pb_add pv pm) pV) pM) (pb_pow pb_id k)) ps)
        (pb_const 4)
    have pF : Pb F :=
      pb_add (pb_pow pB 24) (pb_mul (p2 e)
        (pb_pow (pb_add (pb_mul (pb_const 20) (pb_pow pB 2)) (pb_const 2)) c₀))
    obtain ⟨e', n₂, hF'⟩ := pF
    refine ⟨e', max n₁ n₂, fun n hn => ?_⟩
    have hNn : Nf n ≤ n := h1 n (le_of_max_le_left hn)
    have ts : n ^ k ≤ sN (Nf n) := big k n (Nf n) (by simp only [hNf]; omega)
    obtain ⟨ρ', r1, r2⟩ := htr (data v m ψ n (Nf n) (sN (Nf n)) (n ^ k) hNn (hv _) ts) (d + c)
      (2 ^ (e * Nf n)) (href (Nf n) (by
        have : N1 ≤ N2 := le_max_right _ _
        simp only [hNf]; omega))
    exact ⟨ρ', r1, r2.trans (hF' n (le_of_max_le_right hn))⟩


theorem theorem_6_7 : ∃ (N M : ℕ → ℕ) (γ : (n : ℕ) → Fin (M n) → Finset (Lit (N n))),
    (∀ n, Unsat (γ n)) ∧ (∃ a : ℕ, ∀ n, N n ≤ (n + 2) ^ a ∧ M n ≤ (n + 2) ^ a) ∧
    (∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v : RefVar (N n) (M n) (n ^ k) → Bool,
      ∃ Γ ∈ refCNF (γ n) (n ^ k), ∀ ψ ∈ Γ, PKFormula.eval v ψ = false) ∧
    ∃ c : ℕ, ∀ k d : ℕ,
      (∃ e m₀ : ℕ, ∀ m ≥ m₀, ∃ ρ : List (Cedent (Fin (m ^ 2) × Fin m)),
        IsPKRefutation d (phpCNF (m ^ 2) m) ρ ∧ derivSize ρ ≤ m ^ e) →
      ∃ e' n₀ : ℕ, ∀ n ≥ n₀, ∃ ρ : List (Cedent (RefVar (N n) (M n) (n ^ k))),
        IsPKRefutation (d + c) (refCNF (γ n) (n ^ k)) ρ ∧ derivSize ρ ≤ n ^ e' :=
  of_leaf RefWPHP.Supplement.theorem_6_7_core

end RefWPHP.Dev.T67
end
end

section
namespace RefWPHP

namespace Supplement

theorem chk_theorem_6_7 : ∃ (N M : ℕ → ℕ) (γ : (n : ℕ) → Fin (M n) → Finset (Lit (N n))),
    (∀ n, Unsat (γ n)) ∧ (∃ a : ℕ, ∀ n, N n ≤ (n + 2) ^ a ∧ M n ≤ (n + 2) ^ a) ∧
    (∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v : RefVar (N n) (M n) (n ^ k) → Bool,
      ∃ Γ ∈ refCNF (γ n) (n ^ k), ∀ ψ ∈ Γ, PKFormula.eval v ψ = false) ∧
    ∃ c : ℕ, ∀ k d : ℕ,
      (∃ e m₀ : ℕ, ∀ m ≥ m₀, ∃ ρ : List (Cedent (Fin (m ^ 2) × Fin m)),
        IsPKRefutation d (phpCNF (m ^ 2) m) ρ ∧ derivSize ρ ≤ m ^ e) →
      ∃ e' n₀ : ℕ, ∀ n ≥ n₀, ∃ ρ : List (Cedent (RefVar (N n) (M n) (n ^ k))),
        IsPKRefutation (d + c) (refCNF (γ n) (n ^ k)) ρ ∧ derivSize ρ ≤ n ^ e' := RefWPHP.Dev.T67.theorem_6_7

end Supplement

end RefWPHP
end

theorem solution : type_of% @RefWPHP.Supplement.chk_theorem_6_7 := @RefWPHP.Supplement.chk_theorem_6_7
