-- Prove2me | solution 1 for QuadraticPST.thm12
-- status  : ACCEPTED   (prove)
-- author  : @frederico.cancado
-- created : 2026-12-19T02:06:23.855847+00:00
-- url     : https://prove2.me/submissions/3e8da349-54c7-4179-b5a4-8dfa63343edf

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecificLimits.Basic

-- Adapted for Lean 4.33.1 from github.com/frederico-cancado/quadraticPST (8f0e64b), Apache-2.0.
-- Frederico Cançado, Gabriel Coutinho and Thomás Jung Spier.

-- PST.Basic
section
/-! A denominator-cleared form of equation (2.4) of the quadratic manuscript.
A single positive integer weight is attached to each vertex. Only the
weights of the two distinguished vertices have to be equal. -/

namespace PST

variable {V : Type*} [Fintype V]

/-- A locally checkable Krawtchouk certificate at scale t. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (d t : ℕ) where
  rank : V → ℕ
  w : V → ℕ
  tpos : 0 < t
  pos : ∀ x, 0 < w x
  bound : ∀ x, rank x ≤ d
  left : ∀ x, rank x = 0 ↔ x = u
  right : ∀ x, rank x = d ↔ x = v
  ends : w u = w v
  step : ∀ x y, G.Adj x y → rank y + 1 = rank x ∨ rank x + 1 = rank y
  lower : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank y + 1 = rank x then w y else 0) = t * rank x * w x
  upper : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank x + 1 = rank y then w y else 0) = t * (d - rank x) * w x

end PST
end

-- PST.Width
section
namespace PST

/-- Distinct labels within each rank. This form of a width bound is
preserved by taking fibres and products without counting rank slices again. -/
def Width {V : Type*} (r : V → ℕ) (N : ℕ) : Prop :=
  ∃ label : V → ℕ, (∀ x, label x < N) ∧
    ∀ x y, r x = r y → label x = label y → x = y

theorem Width.mono {V : Type*} {r : V → ℕ} {m n : ℕ} (h : Width r m)
    (hm : m ≤ n) : Width r n := by
  obtain ⟨l, hl, inj⟩ := h
  exact ⟨l, fun x => (hl x).trans_le hm, inj⟩

theorem Width.card {V : Type*} [Fintype V] {r : V → ℕ} {n : ℕ} (h : Width r n) (k : ℕ) :
    (Finset.univ.filter fun x => r x = k).card ≤ n := by
  obtain ⟨l, hl, inj⟩ := h
  rw [← Finset.card_range n]
  exact Finset.card_le_card_of_injOn l
    (fun x _ => Finset.mem_range.mpr (hl x))
    (fun x hx y hy => inj x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))

theorem Width.trivial {V : Type*} [Fintype V] (r : V → ℕ) :
    Width r (Fintype.card V) :=
  ⟨fun x => (Fintype.equivFin V x).val, fun x => (Fintype.equivFin V x).isLt,
   fun _ _ _ he => (Fintype.equivFin V).injective (Fin.ext he)⟩

theorem Width.product {X Y : Type*} [Fintype Y] {r : X → ℕ} {m : ℕ}
    (h : Width r m) (s : Y → ℕ) :
    Width (fun p : X × Y => r p.1 + s p.2) (m * Fintype.card Y) := by
  obtain ⟨l, hl, inj⟩ := h
  let L : X × Y → Fin m × Y := fun p => (⟨l p.1, hl p.1⟩, p.2)
  let e := Fintype.equivFin (Fin m × Y)
  refine ⟨fun p => (e (L p)).val, fun p => ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using (e (L p)).isLt
  · rintro ⟨x,y⟩ ⟨x',y'⟩ hr he
    have heq := e.injective (show e (L (x,y)) = e (L (x',y')) from Fin.ext he)
    obtain rfl : y = y' := congrArg Prod.snd heq
    exact Prod.ext (inj _ _ (Nat.add_right_cancel hr)
      (congrArg (fun a => a.1.val) heq)) rfl

end PST
end

-- PST.Layer
section
/-! Exact statement of the single layer extension problem, Lemma 3.1. -/
namespace PST

def M (d : ℕ) := 262144 * d
def Q (d i : ℕ) := 16 * 128 ^ (2*i) * d.choose i
def beta (d i : ℕ) := 65536 * (d + 1 - i)

structure Layer where
  n : ℕ
  e : Fin n → ℕ
  K : ℕ

def Layer.w (f : Layer) (x : Fin f.n) := 2 ^ f.e x
def Layer.count (f : Layer) (j : ℕ) := (Finset.univ.filter (fun x => f.e x = j)).card

structure Good (d i : ℕ) (f : Layer) : Prop where
  norm : (∑ x, (f.w x)^2) = Q d i
  cap : ∀ x, f.e x ≤ f.K
  low : ∀ j ≤ f.K, 8192 ≤ f.count j
  high : ∀ j ≤ f.K, f.count j ≤ 16 * M d
  top : M d ≤ f.count f.K

def Block (d i : ℕ) (f g : Layer) : Prop :=
  ∃ B : Fin f.n → Fin g.n → ℕ, (∀ x y, B x y ≤ 7) ∧
    (∀ y, ∑ x, B x y * f.w x = 4*i * g.w y) ∧
    (∀ x, ∑ y, B x y * g.w y = beta d i * f.w x)

/-- Exactly the input required at each non-star interface. -/
def Extension : Prop :=
  ∀ (d i : ℕ), 2 ≤ i → 2*i ≤ d → ∀ f : Layer, Good d (i-1) f →
    ∃ g : Layer, Good d i g ∧ Block d i f g ∧
      g.n ≤ f.n / 2 + 8196 * g.K + 16 * M d

end PST
end

-- PST.Weighted
section
namespace PST

universe a

/-- The rank and weight identities for the intermediate multigraph. Endpoint
stars have multiplicity one. The rank test precludes loops and, since d ≥ 2,
edges directly between the endpoints. -/
structure WeightedCertificate {V : Type a} [Fintype V] (M : V → V → ℕ)
    (u v : V) (d t : ℕ) where
  rank : V → ℕ
  w : V → ℕ
  tpos : 0 < t
  pos : ∀ x, 0 < w x
  bound : ∀ x, rank x ≤ d
  left : ∀ x, rank x = 0 ↔ x = u
  right : ∀ x, rank x = d ↔ x = v
  ends : w u = w v
  step : ∀ x y, 0 < M x y → rank y + 1 = rank x ∨ rank x + 1 = rank y
  lower : ∀ x, (∑ y, M x y * (if rank y + 1 = rank x then w y else 0)) = t * rank x * w x
  upper : ∀ x, (∑ y, M x y * (if rank x + 1 = rank y then w y else 0)) = t * (d - rank x) * w x
  symm : ∀ x y, M x y = M y x
  small : ∀ x y, M x y ≤ 8
  stars : ∀ x y, x = u ∨ x = v → M x y ≤ 1
  dist : 2 ≤ d

end PST
end

-- PST.Slice
section
namespace PST

structure Slice where
  n : ℕ
  w : Fin n → ℕ
  pos : ∀ x, 0 < w x

def pole (m : ℕ) : Slice := ⟨1, fun _ => 512*128^m, fun _ => by positivity⟩

def Link (d i : ℕ) (s t : Slice) : Prop :=
  ∃ B : Fin s.n → Fin t.n → ℕ,
    (∀ x y, B x y ≤ 8) ∧ (i = 1 ∨ i = d → ∀ x y, B x y ≤ 1) ∧
    (∀ y, ∑ x, B x y * s.w x = 512 * i * t.w y) ∧
    (∀ x, ∑ y, B x y * t.w y = 512 * (d+1-i) * s.w x)

end PST
end

-- PST.Assemble
section
/-!
# Assembly of a weighted certificate

The vertex type is a disjoint union indexed by ranks. Pick one witness for
each consecutive link, and use its transpose in the reverse direction.
-/

namespace PST

set_option backward.isDefEq.respectTransparency false
namespace Assembly

variable {d m : ℕ} {a : ℕ → Slice}

/-- A block for any pair of ranks. Its entries will only be used if the
second rank is the successor of the first. -/
private structure Panel (d i j : ℕ) (s t : Slice) where
  B : Fin s.n → Fin t.n → ℕ
  small : ∀ x y, B x y ≤ 8
  stars : j = 1 ∨ j = d → ∀ x y, B x y ≤ 1
  down : i+1 = j → ∀ y, ∑ x, B x y * s.w x = 512 * j * t.w y
  up : i+1 = j → ∀ x, ∑ y, B x y * t.w y = 512 * (d-i) * s.w x

private theorem panels (hl : ∀ i, 1 ≤ i → i ≤ d → Link d i (a (i-1)) (a i))
    (i j : Fin (d+1)) : Nonempty (Panel d i.val j.val (a i.val) (a j.val)) := by
  by_cases hij : i.val + 1 = j.val
  · have h := hl j.val (by omega) (by omega)
    rw [show j.val - 1 = i.val by omega] at h
    obtain ⟨B, hs, he, hd, hu⟩ := h
    rw [show d + 1 - j.val = d - i.val by omega] at hu
    exact ⟨B, hs, he, fun _ => hd, fun _ => hu⟩
  · exact ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _,
      fun h => (hij h).elim, fun h => (hij h).elim⟩

private abbrev Vert (d : ℕ) (a : ℕ → Slice) := Σ i : Fin (d + 1), Fin (a i.val).n
private abbrev Panels (d : ℕ) (a : ℕ → Slice) :=
  ∀ i j : Fin (d+1), Panel d i.val j.val (a i.val) (a j.val)

private def rank (x : Vert d a) := x.1.val
private def weight (x : Vert d a) := (a x.1.val).w x.2

private def edge (P : Panels d a) (x y : Vert d a) : ℕ :=
  if rank x + 1 = rank y then (P x.1 y.1).B x.2 y.2
  else if rank y + 1 = rank x then (P y.1 x.1).B y.2 x.2 else 0

private theorem symm (P : Panels d a) (x y : Vert d a) : edge P x y = edge P y x := by
  unfold edge
  split_ifs <;> first | rfl | omega

private theorem small (P : Panels d a) (x y : Vert d a) : edge P x y ≤ 8 := by
  unfold edge
  split_ifs
  · exact (P _ _).small _ _
  · exact (P _ _).small _ _
  · exact Nat.zero_le _

private theorem stars (P : Panels d a) (x y : Vert d a) (h : rank x = 0 ∨ rank x = d) :
    edge P x y ≤ 1 := by
  unfold edge
  have hy : rank y ≤ d := Nat.le_of_lt_succ y.1.isLt
  split_ifs with hx hy'
  · exact (P x.1 y.1).stars (Or.inl (show rank y = 1 by omega)) _ _
  · exact (P y.1 x.1).stars (Or.inr (show rank x = d by omega)) _ _
  · exact Nat.zero_le _

private theorem step (P : Panels d a) (x y : Vert d a) (h : 0 < edge P x y) :
    rank y + 1 = rank x ∨ rank x + 1 = rank y := by
  unfold edge at h
  split_ifs at h <;> omega

private theorem lower (P : Panels d a) (x : Vert d a) :
    (∑ y, edge P x y * (if rank y + 1 = rank x then weight y else 0)) =
      512 * rank x * weight x := by
  rw [Fintype.sum_sigma]
  by_cases h : rank x = 0
  · simp [h]
  · let j : Fin (d+1) := ⟨rank x - 1, by unfold rank; omega⟩
    have hj : j.val + 1 = rank x := Nat.sub_add_cancel (by omega)
    have hk : rank x + 1 ≠ j.val := by omega
    rw [Finset.sum_eq_single j]
    · simp only [edge, rank, weight, if_pos (show j.val + 1 = x.1.val from hj),
        if_neg (show x.1.val + 1 ≠ j.val from hk)]
      exact (P j x.1).down hj x.2
    · intro k _ hkj
      have hh : k.val + 1 ≠ rank x := fun he => hkj (Fin.ext (by omega))
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (show rank (a := a) (d := d) ⟨k,y⟩ + 1 ≠ rank x from hh), mul_zero]
    · simp

private theorem upper (P : Panels d a) (x : Vert d a) :
    (∑ y, edge P x y * (if rank x + 1 = rank y then weight y else 0)) =
      512 * (d - rank x) * weight x := by
  rw [Fintype.sum_sigma]
  by_cases h : rank x = d
  · rw [h, Nat.sub_self, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg (show d + 1 ≠ rank (a := a) (d := d) ⟨j,y⟩ from j.isLt.ne'), mul_zero]
  · let j : Fin (d+1) := ⟨rank x + 1, by unfold rank at *; omega⟩
    have hj : rank x + 1 = j.val := rfl
    rw [Finset.sum_eq_single j]
    · simp only [edge, rank, weight, if_pos (show x.1.val + 1 = j.val from hj)]
      exact (P x.1 j).up hj x.2
    · intro k _ hkj
      have hh : rank x + 1 ≠ k.val := fun he => hkj (Fin.ext he.symm)
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (show rank x + 1 ≠ rank (a := a) (d := d) ⟨k,y⟩ from hh), mul_zero]
    · simp

/-- Pick the unique label in a singleton endpoint layer. -/
private theorem unique_pole (j : Fin (d+1)) (h : a j.val = pole m) :
    ∃ z : Vert d a, rank z = j.val ∧ weight z = 512 * 128^m ∧
      ∀ x : Vert d a, rank x = j.val ↔ x = z := by
  have hc : (a j.val).n = 1 := congrArg Slice.n h
  let k : Fin (a j.val).n := ⟨0, by omega⟩
  have he : ∀ y, (a j.val).w y = 512 * 128^m := by rw [h]; exact fun _ => rfl
  refine ⟨⟨j, k⟩, rfl, he k, ?_⟩
  rintro ⟨i, p⟩
  constructor
  · intro h'
    have hij : i = j := Fin.ext h'
    subst i
    have hk : p = k := Fin.ext (by omega)
    rw [hk]
  · intro h'
    exact congrArg rank h'

private theorem size (N : ℕ) (hN : ∀ i, i ≤ d → (a i).n ≤ N) :
    Fintype.card (Vert d a) ≤ (d+1)*N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (d+1), N := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_fin]
      exact hN i.val (Nat.le_of_lt_succ i.isLt)
    _ = _ := by simp

end Assembly

open Assembly in
/-- Adjacent links with equal singleton endpoint profiles give a global
weighted certificate. The size bound is uniform in the individual slices. -/
theorem assemble {d m : ℕ} (hd : 2 ≤ d) (a : ℕ → Slice)
    (ha : a 0 = pole m) (hb : a d = pole m)
    (hl : ∀ i, 1 ≤ i → i ≤ d → Link d i (a (i-1)) (a i))
    (N : ℕ) (hN : ∀ i, i ≤ d → (a i).n ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (A : V → V → ℕ) (u v : V),
      (∃ C : WeightedCertificate A u v d 512, Width C.rank N) ∧ Fintype.card V ≤ (d+1)*N := by
  obtain ⟨u, hu, wu, lu⟩ := unique_pole (a := a) (d := d) ⟨0, by omega⟩ ha
  obtain ⟨v, hv, wv, rv⟩ := unique_pole (a := a) (d := d) ⟨d, by omega⟩ hb
  let P : Panels d a := fun i j => Classical.choice (panels hl i j)
  have hw : Width (rank (a := a) (d := d)) N := by
    refine ⟨fun x => x.2.val, fun x => x.2.isLt.trans_le (hN x.1.val (by omega)), ?_⟩
    rintro ⟨i,x⟩ ⟨k,y⟩ h e
    obtain rfl : i = k := Fin.ext h
    exact congrArg (Sigma.mk i) (Fin.ext e)
  refine ⟨Vert d a, inferInstance, edge P, u, v, ?_, size N hN⟩
  refine ⟨{
    rank := rank
    w := weight
    tpos := by decide
    pos := fun x => (a x.1.val).pos x.2
    bound := fun x => Nat.le_of_lt_succ x.1.isLt
    left := lu
    right := rv
    ends := wu.trans wv.symm
    step := step P
    lower := lower P
    upper := upper P
    symm := symm P
    small := small P
    stars := ?_
    dist := hd }, hw⟩
  intro x y h
  apply stars P
  exact h.imp (lu x).mpr (rv x).mpr

end PST
end

-- PST.Assembly
section
/-! Reflection is on the rescaled columns. This keeps all weights integral. -/
namespace PST

set_option backward.isDefEq.respectTransparency false

def leaves (d : ℕ) : Layer := ⟨M d, fun _ => 0, 0⟩

theorem leaves_good {d : ℕ} (hd : 2 ≤ d) : Good d 1 (leaves d) := by
  constructor
  · simp [Layer.w, leaves, Q, M]
  · simp [leaves]
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [Layer.count, leaves, this, M]
    omega
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [Layer.count, leaves, this]
    omega
  · simp [Layer.count, leaves]

def scaled (m i : ℕ) (f : Layer) : Slice :=
  ⟨f.n, fun x => 128^(m+1-i) * f.w x, fun x => by unfold Layer.w; positivity⟩

theorem link_star (m : ℕ) : Link (2*m) 1 (pole m) (scaled m 1 (leaves (2*m))) := by
  refine ⟨fun _ _ => 1, by simp, by simp, ?_, ?_⟩
  · intro y
    simp [pole, scaled, leaves, Layer.w]
  · intro x
    simp [pole, scaled, leaves, Layer.w, M]
    ring

theorem link_block {m i : ℕ} {f g : Layer} (hi : 2 ≤ i) (him : i ≤ m)
    (h : Block (2*m) i f g) :
    Link (2*m) i (scaled m (i-1) f) (scaled m i g) := by
  obtain ⟨B, hb, h1, h2⟩ := h
  refine ⟨B, fun x y => (hb x y).trans (by decide), by omega, ?_, ?_⟩
  · intro y
    change ∑ x, B x y * (128 ^ (m+1-(i-1)) * f.w x) = 512 * i * (128^(m+1-i) * g.w y)
    simp_rw [mul_left_comm (B _ y), ← Finset.mul_sum, h1,
      show m+1-(i-1) = m+1-i+1 by omega, pow_succ]
    ring
  · intro x
    change ∑ y, B x y * (128^(m+1-i) * g.w y) = 512 * (2*m+1-i) * (128^(m+1-(i-1)) * f.w x)
    simp_rw [mul_left_comm (B x _), ← Finset.mul_sum, h2, beta,
      show m+1-(i-1) = m+1-i+1 by omega, pow_succ]
    ring

theorem Link.reflect {d i : ℕ} {s t : Slice} (hi : 1 ≤ i) (hid : i ≤ d)
    (h : Link d i s t) : Link d (d+1-i) t s := by
  obtain ⟨B, hb, hs, h1, h2⟩ := h
  refine ⟨fun x y => B y x, fun x y => hb y x,
    fun he x y => hs (by omega) y x, h2, ?_⟩
  rw [show d + 1 - (d + 1 - i) = i by omega]
  exact h1

def mirror (m : ℕ) (a : ℕ → Slice) (i : ℕ) := a (min i (2*m-i))

theorem mirror_links {m : ℕ} {a : ℕ → Slice}
    (h : ∀ i, 1 ≤ i → i ≤ m → Link (2*m) i (a (i-1)) (a i)) :
    ∀ i, 1 ≤ i → i ≤ 2*m → Link (2*m) i (mirror m a (i-1)) (mirror m a i) := by
  intro i hi him
  unfold mirror
  by_cases hle : i ≤ m
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    exact h i hi hle
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    have hh := Link.reflect (d := 2*m) (i := 2*m+1-i) (by omega) (by omega)
      (h (2*m+1-i) (by omega) (by omega))
    rw [show 2*m+1-(2*m+1-i) = i by omega, show 2*m+1-i-1 = 2*m-i by omega] at hh
    rw [show 2*m-(i-1) = 2*m+1-i by omega]
    exact hh

end PST
end

-- PST.Budgets
section
/-!
# Row budgets for the quadratic construction

Integer version of the arithmetic in §§3.3–3.4. All inequalities have been
cleared of denominators, so e.g. “rich” at stage b means 8b ≤ βw.
Here M = 512² d and C = 8192. A pair request uses two tokens from one row.
-/

namespace PST.Budget
open Finset

/-- Lower-stage box count. First round up, then advance at most three steps
to the prescribed class modulo four. -/
def boxes (T L residue : Nat) : Nat :=
  let n := 8192 + (2*T + L - 1) / L
  n + (residue + 4 - n % 4) % 4

theorem boxes_spec {T L residue : Nat} (hL : 0 < L) :
    let n := boxes T L residue
    8192 ≤ n ∧ n % 4 = residue % 4 ∧ 8192 * L + 2*T ≤ n * L ∧
    n * L < 8196 * L + 2*T := by
  let q := (2*T + L - 1) / L
  let m := 8192 + q
  let a := (residue + 4 - m % 4) % 4
  have ha : a < 4 := by unfold a; omega
  have hq : 2*T ≤ q * L ∧ q * L < 2*T + L := by
    have h := Nat.div_add_mod' (2*T + L - 1) L
    have h' := Nat.mod_lt (2*T + L - 1) hL
    unfold q
    omega
  have hmul := Nat.mul_le_mul_right L (show a ≤ 3 by omega)
  change 8192 ≤ m+a ∧ (m+a) % 4 = residue % 4 ∧ 8192 * L + 2*T ≤ (m+a)*L ∧
    (m+a)*L < 8196*L + 2*T
  have hm : 8192 ≤ m := Nat.le_add_right _ _
  refine ⟨Nat.le_trans hm (Nat.le_add_right _ _), ?_, ?_, ?_⟩
  · unfold a; omega
  · unfold m; rw [Nat.add_mul, Nat.add_mul]; omega
  · unfold m; rw [Nat.add_mul, Nat.add_mul]; omega

/-- Compulsory weight T is less than 4 M L, by the dyadic geometric sum. -/
theorem boxes_lt {M T L residue : Nat} (hM : 8196 ≤ M) (hL : 0 < L)
    (hT : T < 4*M*L) : boxes T L residue < 9*M := by
  have h := (boxes_spec (T := T) (residue := residue) hL).2.2.2
  have h₁ := Nat.mul_le_mul_right L hM
  apply Nat.lt_of_mul_lt_mul_right (a := L)
  rw [Nat.mul_assoc] at hT ⊢
  omega

/-- Correcting the residue with y pairs below denomination u leaves the boxes
at most half full. -/
theorem half_full {T L residue y u : Nat} (hL : 0 < L) (hu : 8*u ≤ L) (hy : y < u) :
    2 * (T + 2*y) ≤ boxes T L residue * L := by
  have h := (boxes_spec (T := T) (residue := residue) hL).2.2.1
  omega

/-- If the total weight is at most half the available volume, a new item
of size at most a quarter of a box fits, provided the lightest box is used. -/
theorem fits_lightest {W L n light item : Nat} (hn : 0 < n)
    (hvol : 2*W ≤ n*L) (hlight : n*light ≤ W) (hitem : 4*item ≤ L) :
    light + item ≤ L := by
  have h : 2*light ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [Nat.mul_left_comm]; omega
  omega

/-- Removing pairs with total coin value V % u leaves a multiple of 2u
in the compulsory-plus-selected material. Other contributions are encoded
in K multiples of 2u. -/
theorem residue_correction {V u T K : Nat} 
    (h : 2*u ∣ T + 2*V + 2*u*K) :
    2*u ∣ T + 2*(V % u) := by
  have h' : T + 2*V + 2*u*K = T + 2*(V % u) + 2*u*(V/u + K) := by
    rw [Nat.mul_add, Nat.mul_assoc]
    have hq := Nat.div_add_mod V u
    rw [Nat.mul_assoc] 
    omega
  rw [h', ← Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)] at h
  exact h

/-- Number of pairs assigned to row r by a consecutive cyclic run of P
requests starting at offset s among c rows. -/
def cyclic (c r s P : Nat) : Nat := (s + r + P) / c - (s + r) / c

theorem cyclic_add (c r s P Q : Nat) :
    cyclic c r s (P+Q) = cyclic c r s P + cyclic c r (s+P) Q := by
  have h₁ := Nat.div_le_div_right (show s+r ≤ s+r+P by omega) (c := c)
  have h₂ := Nat.div_le_div_right (show s+r+P ≤ s+r+P+Q by omega) (c := c)
  unfold cyclic
  rw [Nat.add_right_comm s P r, ← Nat.add_assoc]
  omega

/-- In c rows, no row gets more than k requests from a consecutive run
of length ≤ k c. -/
theorem cyclic_le {c P k : Nat} (r s : Nat) (hc : 0 < c) (h : P ≤ k*c) :
    cyclic c r s P ≤ k := by
  have h₁ := Nat.div_le_div_right (Nat.add_le_add_left h (s+r)) (c := c)
  rw [Nat.add_mul_div_right _ _ hc] at h₁
  unfold cyclic
  omega

/-- The per-entry bound, independent of the total row usage. -/
theorem entry_le_seven {c P forced : Nat} (r s : Nat) (hc : 0 < c)
    (hf : forced ≤ 1) (hP : P ≤ 3) :
    forced + 2 * cyclic c r s P ≤ 7 := by
  have h := cyclic_le (k := 3) (P := P) r s hc (by omega)
  omega

/-- The top row has at most one pair per box, regardless of how many
pairs it supplies over the whole stage. -/
theorem entry_le_three {M F c L P h forced : Nat} (r s : Nat) (hM : 0 < M)
    (hc : M ≤ c) (hF : 0 < F) (hh : 128*h ≤ M)
    (hL : 2*L ≤ h*F) (hP : P*(2*F) ≤ L) (hf : forced ≤ 1) :
    forced + 2 * cyclic c r s P ≤ 3 := by
  have hp : P ≤ c := by
    have h₁ := Nat.mul_le_mul_right F (show h ≤ c by omega)
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [Nat.mul_left_comm] at hP
    omega
  have h₂ := cyclic_le (k := 1) (P := P) r s (show 0 < c by omega) (by omega)
  omega

/-- Explicit cyclic allocation is lossless: summing its row counts gives
exactly P. This elementary auxiliary sum avoids requiring divisibility of P. -/
private theorem stair (c s : Nat) (hc : 0 < c) :
    (∑ r ∈ range c, (s+r) / c) = s := by
  have telescope : ∀ n a : Nat,
      (∑ r ∈ range n, (a+1+r)/c) + a / c =
        (∑ r ∈ range n, (a+r)/c) + (a+n) / c := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      rw [show a+1+n = a+(n+1) by omega]
      omega
  have init : ∀ n ≤ c, (∑ r ∈ range n, (0+r)/c) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega)]
      simp [Nat.div_eq_of_lt (show n < c by omega)]
  induction s with
  | zero => exact init c (Nat.le_refl c)
  | succ s ih =>
    have h := telescope c s
    rw [ih, Nat.add_div_right _ hc] at h
    omega

theorem cyclic_sum {c : Nat} (s P : Nat) (hc : 0 < c) :
    (∑ r ∈ range c, cyclic c r s P) = P := by
  have telescope : ∀ n : Nat,
      (∑ r ∈ range n, cyclic c r s P) +
      (∑ r ∈ range n, (s+r)/c) =
      (∑ r ∈ range n, (s+P+r)/c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h : cyclic c n s P + (s+n)/c = (s+P+n)/c := by
        rw [cyclic, Nat.add_right_comm s P n]
        exact Nat.sub_add_cancel (Nat.div_le_div_right (Nat.le_add_right _ _))
      omega
  have h := telescope c
  rw [stair c _ hc, stair c _ hc] at h
  omega

/-- For a non-maximum weight with b ≤ w the *total* stage usage, as
opposed to one entry, is at most M/128. -/
theorem early_usage {M c n P forced : Nat} (r s : Nat)
    (hM : 8196 ≤ M) (hc : 8192 ≤ c) (hn : n < 9*M) (hP : P ≤ 3*n)
    (hf : forced ≤ 1) :
    128 * (forced + 2 * cyclic c r s P) ≤ M := by
  let k := (3*n + 8191) / 8192
  have h₁ : P ≤ k*8192 := by unfold k; omega
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left k hc)
  have h₃ := cyclic_le r s (by omega) h₂
  unfold k at h₃
  omega

/-- For a maximum-weight row, use the total volume nL rather than the
number of boxes to bound the total pair count P of this denomination. -/
theorem top_usage {M c F L P h forced T residue : Nat} (r s : Nat)
    (hM : 0 < M) (hc : M ≤ c) (hF : 0 < F) (hh : 128*h ≤ M)
    (hL : 2*L ≤ h*F) (hpos : 0 < L)
    (hT : T < 32*M*F) (hP : P*(2*F) ≤ boxes T L residue * L) (hf : forced ≤ 1) :
    forced + 2 * cyclic c r s P < 100 := by
  have h₁ := (boxes_spec (T := T) (residue := residue) hpos).2.2.2
  have h₂ := Nat.mul_le_mul_right F hh
  have h₃ := Nat.mul_le_mul_right F hc
  rw [Nat.mul_assoc] at h₂ hT
  rw [Nat.mul_left_comm] at hP
  have hp : P ≤ 49*c := by
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [Nat.mul_assoc]
    omega
  have h₄ := cyclic_le r s (by omega) hp
  omega


/-- Charge for all stages strictly before j. -/
def spent (U : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => spent U j + U j * 2^j

/-- The dyadic geometric bound with denominators cleared. -/
theorem spent_bound {U : Nat → Nat} {a M j : Nat} (h : ∀ k < j, a * U k ≤ M) :
    a * spent U j ≤ M * 2^j := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    specialize ih (fun k hk => h k (by omega))
    have h' := Nat.mul_le_mul_right (2^j) (h j (by omega))
    rw [spent, Nat.mul_add, ← Nat.mul_assoc a (U j), Nat.pow_succ,
      ← Nat.mul_assoc]
    omega

/-- The per-stage usage bounds until b ≤ w imply that even *including*
the current request at least 7/8 of the initial budget remains. -/
theorem early_fits {U : Nat → Nat} {M β w j : Nat} (hb : 2^j ≤ w)
    (hβ : M ≤ 8*β) (h : ∀ k ≤ j, 128 * U k ≤ M) :
    8 * spent U (j+1) ≤ β*w := by
  have h₁ := spent_bound (j := j+1) (fun k hk => h k (by omega))
  have h₂ := Nat.mul_le_mul_left M hb
  have h₃ := Nat.mul_le_mul_right w hβ
  rw [Nat.pow_succ, ← Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc] at h₃
  omega

/-- A maximum-weight row can meet the whole current request, using only
the previous stages' bound. The statement includes the last stage. -/
theorem top_available {U : Nat → Nat} {β F j P : Nat}
    (h : ∀ k < j, U k < 100) (hβ : 256 * 2^j ≤ β*F)
    (hP : P * 2^j + spent U j = β*F) :
    156 ≤ P := by
  have h₁ := spent_bound (U := U) (a := 1) (M := 100) (j := j)
    (fun k hk => show 1 * U k ≤ 100 from by have := h k hk; omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) (n := j))
  omega

/-- A row's late charges accumulate at most geometrically while it is
rich. No bound on spending after a row becomes poor is needed. -/
theorem late_charges {U : Nat → Nat} {M β w j : Nat}
    (hβ : M ≤ 8*β) (he : ∀ k < j, 2^k ≤ w → 128 * U k ≤ M)
    (hl : ∀ k < j, w < 2^k → 8 * 2^k ≤ β*w → U k ≤ 3)
    (hr : 8 * 2^j ≤ β*w) :
    8 * spent U j ≤ β*w + 24 * 2^j := by
  induction j with
  | zero => simp [spent]
  | succ j ih =>
    by_cases hw : 2^j ≤ w
    · have h₁ := early_fits (U := U) hw hβ (fun k hk =>
        he k (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) hw))
      omega
    · rw [Nat.pow_succ] at hr ⊢
      have hr' : 8 * 2^j ≤ β*w := by omega
      specialize ih (fun k hk => he k (by omega)) (fun k hk => hl k (by omega)) hr'
      have h₁ := Nat.mul_le_mul_right (2^j) (hl j (by omega) (by omega) hr')
      rw [spent]
      omega

/-- §3.4 rich/poor dichotomy including the largest scale. The count P
is taken *before* any requests at j, and so are all the hypotheses on U. -/
theorem rich_poor {U : Nat → Nat} {M β w j P : Nat}
    (hβ : M ≤ 8*β) (he : ∀ k < j, 2^k ≤ w → 128 * U k ≤ M)
    (hl : ∀ k < j, w < 2^k → 8 * 2^k ≤ β*w → U k ≤ 3)
    (hP : P * 2^j + spent U j = β*w) :
    P * 2^j ≤ β*w ∧
    (8 * 2^j ≤ β*w → β*w ≤ 2 * (P * 2^j) ∧ 4 ≤ P) ∧
    (β*w < 8 * 2^j → P ≤ 7) := by
  have hpos := Nat.pow_pos (show 0 < 2 by decide) (n := j)
  refine ⟨by omega, ?_, ?_⟩
  · intro hr
    have h₁ := late_charges hβ he hl hr
    refine ⟨by omega, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hpos
    omega
  · intro hp
    have := Nat.lt_of_mul_lt_mul_right (show P * 2^j < 8 * 2^j by omega)
    omega

/-- One step of greedy residue selection at a rich denomination w:
one pair is available after setting aside the compulsory token. The new
target is strictly below w, exactly the next induction hypothesis. -/
theorem greedy_step {w P y : Nat} (hP : 4 ≤ P) (hy : y < 2*w) :
    let q := min (P / 2) (y / w)
    q ≤ 1 ∧ P % 2 + 2*q ≤ 3 ∧ P % 2 + 2*q ≤ P ∧ y - q*w < w := by
  have h' := (Nat.div_lt_iff_lt_mul (x := y) (by omega : 0 < w)).mpr hy
  have h₁ := Nat.div_add_mod' y w
  have h₂ := Nat.mod_lt y (by omega : 0 < w)
  dsimp only
  rw [Nat.min_eq_right (show y/w ≤ P/2 by omega)]
  omega

/-- An arbitrary number of available pairs from a poor row may be used.
The entire stage is then within both the token budget and entry cap. -/
theorem poor_step {P q : Nat} (hP : P ≤ 7) (hq : q ≤ P/2) :
    P % 2 + 2*q ≤ P ∧ P % 2 + 2*q ≤ 7 := by omega

/-- After parity and pairs are paid, the remaining budget passes exactly
to the next stage. -/
theorem carry {P q b : Nat} (hq : q ≤ P/2) :
    (P % 2 + 2*q) * b + (P/2-q) * (2*b) = P*b := by
  rw [← Nat.mul_assoc, ← Nat.add_mul, show P % 2 + 2*q + (P/2-q)*2 = P by omega]

/-! ## Pair requests and their allocation to rows -/

/-- The top digit is unrestricted. All lower digits are bits. -/
def digit (m a j : ℕ) : ℕ :=
  if j = m then a / 2^m else (a / 2^j) % 2

private theorem digits_telescoping (m a : ℕ) :
    (∑ j ∈ range m, (a / 2^j % 2) * 2^j) + (a/2^m)*2^m = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.div_add_mod' (a / 2^m) 2
    calc
      _ = (∑ j ∈ range m, (a / 2^j % 2) * 2^j) +
          (a / 2^m / 2 * 2 + a / 2^m % 2) * 2^m := by ring
      _ = a := by rw [h, ih]

theorem digit_expansion (m a : ℕ) :
    (∑ j ∈ range (m+1), digit m a j * 2^j) = a := by
  rw [sum_range_succ, show digit m a m = a / 2^m by simp [digit]]
  refine Eq.trans ?_ (digits_telescoping m a)
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [digit, if_neg (Nat.ne_of_lt (mem_range.mp hj))]

/-- Pair requests for residual R, where D = u * 2^m. -/
def pairs (u m R j : ℕ) := digit m (R / (2*u)) j

theorem pair_expansion {u R : ℕ} (m : ℕ) (hR : 2*u ∣ R) :
    (∑ j ∈ range (m+1), pairs u m R j * (2*(u*2^j))) = R := by
  calc
    _ = 2*u * (∑ j ∈ range (m+1), digit m (R / (2*u)) j * 2^j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by unfold pairs; ring
    _ = R := by rw [digit_expansion, Nat.mul_div_cancel' hR]

/-- If D is not the maximum weight F, maximality under D ≤ L/4
forces L < 8D. Thus each smaller weight is used at most three times
in a single residual expansion. -/
theorem pairs_le_three {u m R j : ℕ} (h : j = m → R < 8 * (u*2^j)) :
    pairs u m R j ≤ 3 := by
  unfold pairs digit
  split
  · rename_i hj
    subst j
    have h₁ := h rfl
    rw [Nat.div_div_eq_div_mul]
    have h₂ : R < 2*u*2^m*4 := by
      rw [show 2*u * 2^m * 4 = 8 * (u*2^m) by ring]
      exact h₁
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h₂)
  · omega

theorem pairs_volume (u m R j : ℕ) :
    pairs u m R j * (2 * (u*2^j)) ≤ R := by
  unfold pairs digit
  have aux : R / (2*u) / 2^j * (2 * (u*2^j)) ≤ R := by
    rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc 2 u]
    exact Nat.div_mul_le_self _ _
  split
  · rename_i h; subst j; exact aux
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) aux

/-- A request matrix for one denomination. The cyclic run continues from
one column to the next. -/
def assign {n : ℕ} (c : ℕ) (P : Fin n → ℕ) (r : Fin c) (i : Fin n) : ℕ :=
  cyclic c r.val (∑ k ∈ range i.val, if h : k < n then P ⟨k,h⟩ else 0) (P i)

theorem assign_col {c n : ℕ} (P : Fin n → ℕ) (hc : 0 < c) (i : Fin n) :
    (∑ r, assign c P r i) = P i := by
  unfold assign
  exact Eq.trans (Fin.sum_univ_eq_sum_range (fun r => cyclic c r _ (P i)) c)
    (cyclic_sum _ _ hc)

theorem assign_row {c n : ℕ} (P : Fin n → ℕ) (r : Fin c) :
    (∑ i, assign c P r i) = cyclic c r.val 0 (∑ i, P i) := by
  let f : ℕ → ℕ := fun k => if h : k < n then P ⟨k,h⟩ else 0
  have tel : ∀ m : ℕ, (∑ i ∈ range m, cyclic c r.val (∑ k ∈ range i, f k) (f i)) =
      cyclic c r.val 0 (∑ i ∈ range m, f i) := by
    intro m
    induction m with
    | zero => simp [cyclic]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ f, ih, cyclic_add, Nat.zero_add]
  have h := tel n
  rw [Finset.sum_range, Finset.sum_range f] at h
  simp only [f, dif_pos (Fin.isLt _)] at h
  exact h

section
variable {V : Type*} [Fintype V] {n : ℕ}

/-- Multiplicity of a weight in the incoming layer. -/
def mult (f : V → ℕ) (w : ℕ) := Fintype.card {v // f v = w}

/-- Extend a matrix for a denomination by zero to the full row set. -/
noncomputable def fromClass (f : V → ℕ) (w : ℕ) (P : Fin n → ℕ) (v : V)
    (i : Fin n) : ℕ :=
  if h : f v = w then assign (mult f w) P
      ((Fintype.equivFin {v // f v = w}) ⟨v,h⟩) i else 0

theorem fromClass_column {f : V → ℕ} {w : ℕ} (P : Fin n → ℕ)
    (hc : 0 < mult f w) (i : Fin n) :
    (∑ v, 2 * fromClass f w P v i * f v) = P i * (2*w) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v => f v = w)]
  have hz : (∑ v : {v // ¬f v = w}, 2 * fromClass f w P v.val i * f v.val) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp only [fromClass, dif_neg v.property, Nat.mul_zero, Nat.zero_mul]
  rw [hz, Nat.add_zero]
  calc
    _ = (∑ v : {v // f v = w}, assign (mult f w) P
      ((Fintype.equivFin {v // f v = w}) v) i) * (2*w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [fromClass, dif_pos v.property, v.property]
      ring
    _ = P i * (2*w) := by
      rw [Equiv.sum_comp (Fintype.equivFin {v // f v = w})
        (fun r => assign (mult f w) P r i)]
      exact congrArg (fun x => x * (2*w)) (assign_col P hc i)

/-- Pair matrix (counts of pairs, not tokens) for all residual columns. -/
noncomputable def fill (f : V → ℕ) (u m : ℕ) (R : Fin n → ℕ) (v : V) (i : Fin n) : ℕ :=
  ∑ j ∈ range (m+1), fromClass f (u*2^j) (fun k => pairs u m (R k) j) v i

/-- Every column is filled to the exact residual capacity. -/
theorem fill_volume {f : V → ℕ} {u m : ℕ} {R : Fin n → ℕ}
    (hc : ∀ j ≤ m, 0 < mult f (u*2^j)) (hR : ∀ i, 2*u ∣ R i) (i : Fin n) :
    (∑ v, 2 * fill f u m R v i * f v) = R i := by
  unfold fill
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← pair_expansion m (hR i)]
  exact Finset.sum_congr rfl (fun j hj =>
    fromClass_column (fun k => pairs u m (R k) j) (hc j (by simpa [Nat.lt_succ_iff] using hj)) i)

/-- Every row belongs to at most one active denomination. -/
theorem fill_row {f : V → ℕ} {u m : ℕ} (R : Fin n → ℕ) (v : V) (hu : 0 < u) :
    (∀ i, fill f u m R v i = 0) ∨
    ∃ (j : ℕ) (_ : j ≤ m) (r : Fin (mult f (f v))),
      f v = u*2^j ∧
      ∀ i, fill f u m R v i = assign (mult f (f v)) (fun k => pairs u m (R k) j) r i := by
  by_cases h : ∃ j ≤ m, f v = u*2^j
  · obtain ⟨j, hj, he⟩ := h
    refine Or.inr ⟨j, hj, (Fintype.equivFin {a // f a = f v}) ⟨v,rfl⟩, he, ?_⟩
    intro i
    unfold fill
    rw [Finset.sum_eq_single_of_mem j (by simpa [Nat.lt_succ_iff] using hj)]
    · rw [← he, fromClass, dif_pos rfl]
    · intro j' _ hne
      have h' : f v ≠ u*2^j' := by
        intro hq
        exact hne (Nat.pow_right_injective (by decide : 2 ≤ 2)
          (Nat.eq_of_mul_eq_mul_left hu (hq.symm.trans he)))
      rw [fromClass, dif_neg h']
  · left
    intro i
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [fromClass, dif_neg (show f v ≠ u*2^j from fun he => h ⟨j, by simpa [Nat.lt_succ_iff] using hj, he⟩)]

/-- Data needed to complete the residual columns by binary expansion.
The bounds involving h have been combined as 256L ≤ MF. -/
structure FillSetup (f : V → ℕ) (u m F L M T res : ℕ) (R : Fin n → ℕ) : Prop where
  base : 0 < u
  max : u * 2^m ≤ F
  maximal : u * 2^m < F → L < 8*(u*2^m)
  size : n = boxes T L res
  cap : ∀ i, R i ≤ L
  dvd : ∀ i, 2*u ∣ R i
  low : ∀ j ≤ m, 8192 ≤ mult f (u*2^j)
  high : M ≤ mult f F
  large : 8196 ≤ M
  pos : 0 < L
  limit : 256*L ≤ M*F
  small : n < 9*M
  mass : T < 32*M*F

namespace FillSetup
variable {f : V → ℕ} {u m F L M T res : ℕ} {R : Fin n → ℕ}
    (S : FillSetup f u m F L M T res R)
include S

theorem exact_fill (i : Fin n) :
    (∑ v, 2 * fill f u m R v i * f v) = R i :=
  fill_volume (fun j hj => Nat.lt_of_lt_of_le (by decide) (S.low j hj)) S.dvd i

theorem below_base (v : V) (hv : f v < u) (i : Fin n) :
    fill f u m R v i = 0 := by
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, _, _, h, _⟩
  · exact hz i
  · have h' := Nat.le_mul_of_pos_right u (Nat.pow_pos (n := j) (by decide : 0 < 2))
    omega

theorem minor (v : V) (hv : f v < F) :
    (∀ i, 1 + 2 * fill f u m R v i ≤ 7) ∧
    128 * (1 + 2 * (∑ i, fill f u m R v i)) ≤ M := by
  have hM := S.large
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, hj, r, h, a⟩
  · simp only [hz, sum_const_zero]
    exact ⟨fun _ => by decide, by omega⟩
  have c := S.low j hj
  rw [← h] at c
  have hq (i : Fin n) : pairs u m (R i) j ≤ 3 := by
    apply pairs_le_three
    intro hm
    subst j
    exact Nat.lt_of_le_of_lt (S.cap i) (S.maximal (by omega))
  constructor
  · intro i
    rw [a]
    unfold assign
    exact entry_le_seven _ _ (by omega) (by decide) (hq i)
  · simp only [a]
    rw [assign_row]
    refine early_usage (n := n) _ _ hM c ?_ ?_ (by decide)
    · exact S.small
    · have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
      simpa [Nat.mul_comm 3 n] using h'

theorem major (v : V) (hv : f v = F) :
    (∀ i, 1 + 2 * fill f u m R v i ≤ 3) ∧
    1 + 2 * (∑ i, fill f u m R v i) < 100 := by
  have hM := S.large
  have hF : 0 < F := Nat.lt_of_lt_of_le
    (Nat.mul_pos S.base (Nat.pow_pos (by decide))) S.max
  have c := S.high
  rw [← hv] at c
  rcases fill_row (f := f) (m := m) R v S.base with hz | ⟨j, hj, r, h, a⟩
  · simp only [hz, sum_const_zero]
    exact ⟨fun _ => by decide, by decide⟩
  have hq (i : Fin n) : pairs u m (R i) j * (2*F) ≤ L := by
    have hh := pairs_volume u m (R i) j
    rw [← h, hv] at hh
    exact Nat.le_trans hh (S.cap i)
  have lim := S.limit
  constructor
  · intro i
    rw [a]
    unfold assign
    have hp : pairs u m (R i) j ≤ mult f (f v) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have h₁ := Nat.mul_le_mul_right F c
      have h₂ := hq i
      rw [Nat.mul_left_comm] at h₂
      omega
    have h₁ := cyclic_le (P := pairs u m (R i) j) (k := 1) (c := mult f (f v))
      r.val (∑ k ∈ range i.val, if h : k < n then pairs u m (R ⟨k,h⟩) j else 0)
      (by omega) (by omega)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h₁) 1) (by decide)
  · simp only [a]
    rw [assign_row]
    have h₁ := (boxes_spec (T := T) (residue := res) S.pos).2.2.2
    rw [← S.size] at h₁
    have h₂ := S.mass
    rw [Nat.mul_assoc] at h₂
    have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
    rw [← Finset.sum_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₃
    rw [Nat.mul_left_comm] at h₃
    have hp : (∑ i, pairs u m (R i) j) ≤ 49*mult f (f v) := by
      apply Nat.le_of_mul_le_mul_right _ hF
      have h₄ := Nat.mul_le_mul_right F c
      rw [Nat.mul_assoc]
      omega
    have h₄ := cyclic_le r.val 0 (by omega) hp
    omega

end FillSetup
end
end PST.Budget
end

-- PST.Scale
section
namespace PST
namespace Scale

/-- The base-four logarithm gives the largest target denomination. -/
theorem chooseTop {m q : ℕ} (hm : 0 < m) (hq : 4*m ≤ q) :
    ∃ H : ℕ, 4*m*(2^H)^2 ≤ q ∧ q < 16*m*(2^H)^2 := by
  have hmc : 0 < 4*m := by omega
  have hpos := Nat.div_pos hq hmc
  let H := Nat.log 4 (q/(4*m))
  have lo : 4^H ≤ q/(4*m) := Nat.pow_log_le_self 4 hpos.ne'
  have hi : q/(4*m) < 4^(H+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
  rw [Nat.le_div_iff_mul_le hmc] at lo
  rw [Nat.div_lt_iff_lt_mul hmc, pow_succ] at hi
  have four : (2^H)^2 = (4:ℕ)^H := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  refine ⟨H, ?_, ?_⟩ <;> rw [four] <;> linarith only [lo, hi]

/-- Bounding the product controls each directional coefficient separately,
once the incoming and outgoing masses are comparable. -/
private theorem ratio {a b m x y : ℕ}
    (l : 16*256^2 ≤ a*b) (r : 512^2*(a*b) ≤ m^2)
    (h : b*x^2 ≤ 16*a*y^2) (k : a*y^2 ≤ 16*b*x^2) :
    256*x ≤ a*y ∧ 128*(a*y) ≤ m*x := by
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have t := Nat.mul_le_mul_right (x^2) l
    have u := Nat.mul_le_mul_left a h
    linarith only [t, u]
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have t := Nat.mul_le_mul_right (x^2) r
    have u := Nat.mul_le_mul_left a k
    linarith only [t, u]

/-- Denominator-cleared versions of the inequalities for h and p in §3.1.
In contrast to h, the quantity p need not be integral. -/
theorem bounds {m q R a b F B : ℕ} (hm : 0 < m)
    (hq : m*F^2 ≤ q) (hqt : q < 22*m*F^2)
    (hR : 4*m*B^2 ≤ R) (hRt : R < 16*m*B^2)
    (link : a*R = b*q) (l : 16*256^2 ≤ a*b) (r : 512^2*(a*b) ≤ m^2) :
    (256*F ≤ a*B ∧ 128*(a*B) ≤ m*F) ∧
    (256*B ≤ b*F ∧ 128*(b*F) ≤ m*B) := by
  have h : b*F^2 ≤ 16*a*B^2 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    linarith only [Nat.mul_le_mul_left b hq, Nat.mul_le_mul_left a hRt.le, link]
  have k : a*B^2 ≤ 16*b*F^2 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    linarith only [Nat.mul_le_mul_left b hqt.le, Nat.mul_le_mul_left a hR, link,
      Nat.zero_le (b*m*F^2)]
  refine ⟨ratio l r h k, ratio ?_ ?_ k h⟩ <;> rwa [mul_comm b a]

/-- A geometric sum of powers, in a form useful both for the first and
second moments of a layer. -/
theorem geo (n r : ℕ) :
    r * (∑ k ∈ Finset.range n, r^k) + 1 =
      r^n + (∑ k ∈ Finset.range n, r^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith only [ih]

end Scale


/-- The squared norm of the first layer counts the leaves of the star. -/
theorem Q_one (d : ℕ) : Q d 1 = M d := by simp [Q, M]

/-- Cancellation of the factorial in the quadratic layer recurrence. -/
theorem Q_step (d i : ℕ) (hi : 1 ≤ i) :
    4*i * Q d i = beta d i * Q d (i-1) := by
  cases i with
  | zero => omega
  | succ j =>
    have h := Nat.choose_succ_right_eq d j
    simp only [Q, beta, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
      mul_add, mul_one, pow_add]
    linarith only [congrArg (fun z => 128^(2*j)*z) h]

theorem Q_le (d i : ℕ) (hi : 2*i ≤ d) : Q d i ≤ 2^(4 + 8*d) := by
  calc
    Q d i ≤ 16 * 128^d * 2^d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) hi))
        (Nat.choose_le_two_pow d i)
    _ = 2^(4 + 8*d) := by
      rw [show 128 = 2^7 by decide, show 16 = 2^4 by decide, ← pow_mul, ← pow_add,
        ← pow_add, show 4 + 7*d + d = 4 + 8*d by omega]

namespace Good

variable {d i : ℕ} {f : Layer} (h : Good d i f)
include h

/-- Rewrite a moment as a sum over the occupied levels. -/
theorem sum_by_level (φ : ℕ → ℕ) :
    (∑ x, φ (f.e x)) = ∑ j ∈ Finset.range (f.K + 1), f.count j * φ j := by
  have hm : ∀ x ∈ Finset.univ, f.e x ∈ Finset.range (f.K + 1) :=
    fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (h.cap x))
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x => f.e x = j), φ j := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by simp [Layer.count]

theorem lower_norm : M d * (2 ^ f.K)^2 ≤ Q d i := by
  rw [← h.norm]
  unfold Layer.w
  rw [h.sum_by_level (fun j => (2^j)^2)]
  exact (Nat.mul_le_mul_right _ h.top).trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le (f.count j * (2^j)^2))
      (Finset.mem_range.mpr (Nat.lt_succ_self f.K)))

theorem height (hi : 1 ≤ i) (hid : 2*i ≤ d) : f.K ≤ 5*d := by
  have hm : 1 ≤ M d := by unfold M; omega
  have ht : 2^(2*f.K) ≤ 2^(4+8*d) := by
    rw [mul_comm 2 f.K, pow_mul]
    exact (Nat.le_mul_of_pos_left _ hm).trans (h.lower_norm.trans (Q_le d i hid))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
  omega


theorem largeM : 8192 ≤ M d := by
  have hl := h.low f.K le_rfl
  have hh := h.high f.K le_rfl
  unfold M at *
  omega

private theorem moment (r : ℕ) :
    (∑ x, r^(f.e x)) ≤ 16*M d * ∑ j ∈ Finset.range (f.K + 1), r^j := by
  rw [h.sum_by_level (fun j => r^j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h.high j ?_)
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

theorem totalWeight : (∑ x, f.w x) < 32*M d * 2^f.K := by
  have hg := Scale.geo (f.K + 1) 2
  rw [pow_succ] at hg
  unfold Layer.w
  have hpos := h.largeM
  linarith only [h.moment 2, congrArg (fun z => M d * z) hg, hpos]

theorem upper_norm : Q d i < 22*M d*(2^f.K)^2 := by
  have hg := Scale.geo (f.K + 1) 4
  rw [pow_succ] at hg
  have four (j : ℕ) : ((2:ℕ)^j)^2 = 4^j := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  rw [← h.norm]
  simp only [Layer.w, four]
  have hpos := h.largeM
  linarith only [h.moment 4, congrArg (fun z => M d * z) hg, hpos,
      Nat.zero_le (M d * 4^f.K)]

end Good

/-- All numerical data needed for the largest denomination in an interface.
Here b⋆ = 2^H and F = 2^f.K. The two inequalities on p are cross-multiplied. -/
structure ScaleData (d i : ℕ) (f : Layer) (H h : ℕ) : Prop where
  lower : 4*M d*(2^H)^2 ≤ Q d i
  upper : Q d i < 16*M d*(2^H)^2
  grows : f.K < H
  hdef : h * 2^f.K = 4*i*2^H
  hlo : 256 ≤ h
  hhi : 128*h ≤ M d
  plo : 256 * 2^H ≤ beta d i * 2^f.K
  phi : 128*(beta d i * 2^f.K) ≤ M d * 2^H
  height : H ≤ 5*d

theorem Good.scale {d i : ℕ} {f : Layer} (hf : Good d (i-1) f)
    (hi : 2 ≤ i) (hid : 2*i ≤ d) : ∃ H h, ScaleData d i f H h := by
  have hm : 0 < M d := by unfold M; omega
  have hF : 0 < 2^f.K := Nat.pow_pos (by decide)
  have hp : 0 < M d * (2^f.K)^2 := Nat.mul_pos hm (Nat.pow_pos hF)
  have link := Q_step d i (by omega)
  have huge : 16*(4*i) < beta d i := by unfold beta; omega
  have new : 16*M d*(2^f.K)^2 < Q d i := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*i)
    linarith only [link, Nat.mul_lt_mul_of_pos_right huge hp,
      Nat.mul_le_mul_left (beta d i) hf.lower_norm]
  have hq : 4*M d ≤ Q d i := by
    have ht := Nat.le_mul_of_pos_right (M d) (Nat.pow_pos (n := 2) hF)
    linarith only [ht, new, Nat.zero_le (M d)]
  obtain ⟨H, hl, hu⟩ := Scale.chooseTop hm hq
  have grows : f.K < H := by
    by_contra! he
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) he
    exact (not_le_of_gt (new.trans hu))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
  have low : 16*256^2 ≤ 4*i*beta d i := by
    unfold beta
    have val := Nat.mul_le_mul hi (show 2 ≤ d+1-i by omega)
    linarith only [val]
  have high : 512^2*(4*i*beta d i) ≤ (M d)^2 := by
    unfold beta M
    have val := Nat.mul_le_mul (show i ≤ d by omega) (show d+1-i ≤ d by omega)
    linarith only [val]
  obtain ⟨⟨hh₁, hh₂⟩, hp₁, hp₂⟩ :=
    Scale.bounds hm hf.lower_norm hf.upper_norm hl hu link low high
  have hd : 2^f.K ∣ 4*i*2^H := dvd_mul_of_dvd_right (pow_dvd_pow 2 grows.le) _
  obtain ⟨h, hh⟩ := hd
  rw [mul_comm (2^f.K) h] at hh
  refine ⟨H, h, hl, hu, grows, hh.symm, ?_, ?_, hp₁, hp₂, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hF
    rwa [← hh]
  · apply Nat.le_of_mul_le_mul_right _ hF
    rwa [mul_assoc 128, ← hh]
  · have ht : 2^(2*H) ≤ 2^(4+8*d) := by
      rw [mul_comm 2 H, pow_mul]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*M d)).trans
        (hl.trans (Q_le d i hid))
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht
    omega

end PST
end

-- PST.Stages
section
namespace PST

/-- Columns of a single denomination. -/
structure Batch (f : Layer) where
  n : ℕ
  A : Fin f.n → Fin n → ℕ

def Batch.use {f : Layer} (b : Batch f) (x : Fin f.n) := ∑ y, b.A x y

def Batch.cost {f : Layer} (b : ℕ → Batch f) (x : Fin f.n) (j : ℕ) :=
  Budget.spent (fun k => (b k).use x) j

def forced (f : Layer) (P : Fin f.n → ℕ) := ∑ x, (P x % 2) * f.w x

/-- A completed prefix of the dyadic construction. -/
structure History (d i : ℕ) (f : Layer) (j : ℕ) where
  b : ℕ → Batch f
  P : ℕ → Fin f.n → ℕ
  r : ℕ
  count : ∀ k < j, 8192 ≤ (b k).n ∧ (b k).n < 9*M d
  size : ∀ k < j, (b k).n * (4*i*2^k) < 8196 * (4*i*2^k) + 2 * forced f (P k)
  parity : ∀ k < j, ∀ x, P k x % 2 ≠ 0 → 8 * f.w x ≤ 4*i*2^k
  cap : ∀ k < j, ∀ x y, (b k).A x y ≤ 7
  col : ∀ k < j, ∀ y, ∑ x, (b k).A x y * f.w x = 4*i*2^k
  row : ∀ x, Batch.cost b x j + P j x * 2^j = beta d i * f.w x
  norm : (∑ k ∈ Finset.range j, (b k).n * (2^k)^2) + r * (2^j)^2 = Q d i
  mass : (∑ x, P j x * f.w x) = 4*i*2^j*r
  early : ∀ k < j, ∀ x, f.e x < f.K → 2^k ≤ f.w x → 128 * (b k).use x ≤ M d
  late : ∀ k < j, ∀ x, f.e x < f.K → f.w x < 2^k → 8*2^k ≤ beta d i * f.w x → (b k).use x ≤ 3
  top : ∀ k < j, ∀ x, f.e x = f.K → (b k).use x < 100
  eligible : ∀ k < j, ∀ x, 4*i*2^k < 4*f.w x → (b k).use x = 0

end PST
end

-- PST.Charge
section
/-!
# Counting the lower columns

All bounds in this file are integer inequalities. A useful change of units
is to multiply the charge at level k by 2^(H-k) before summing: this makes
the proof telescope without division or rational numbers.
-/

namespace PST

open Finset

/-- Limit the compulsory weight using both the participating levels and the
total weight of all rows. -/
theorem forced_bounds {d i j : ℕ} {f : Layer} {P : Fin f.n → ℕ} (hi : 2 ≤ i)
    (hd : 2*i ≤ d) (hf : Good d (i-1) f)
    (h : ∀ x, P x % 2 ≠ 0 → 8 * f.w x ≤ 4*i*2^j) :
    forced f P < 4*M d*(4*i*2^j) ∧ forced f P < 32*M d*2^f.K := by
  constructor
  · let L := 4*i*2^j
    have hpos : 8 ≤ L := by
      exact le_trans (by omega : 8 ≤ 4*i) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    let k := Nat.log 2 (L/8)
    let S := univ.filter (fun x => P x % 2 ≠ 0)
    have eq : forced f P = ∑ x ∈ S, f.w x := by
      unfold S forced
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases he : P x % 2 = 0
      · simp [he]
      · simp [show P x % 2 = 1 by omega]
    have hmaps : ∀ x ∈ S, f.e x ∈ range (k+1) := by
      intro x hx
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : L/8 ≠ 0)).mpr
      rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
      exact h x (mem_filter.mp hx).2
    have hbound : forced f P ≤ 16*M d * (∑ n ∈ range (k+1), 2^n) := by
      rw [eq, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
      refine sum_le_sum fun n _ => ?_
      let T := S.filter (fun x => f.e x = n)
      have card : T.card ≤ 16*M d := by
        by_cases ht : T.Nonempty
        · obtain ⟨x, hx⟩ := ht
          have hk : n ≤ f.K := (mem_filter.mp hx).2 ▸ hf.cap x
          exact le_trans (card_le_card (filter_subset_filter _ (subset_univ S))) (hf.high n hk)
        · simp [not_nonempty_iff_eq_empty.mp ht]
      calc
        _ = ∑ _x ∈ T, 2^n := by
          apply sum_congr rfl
          intro x hx
          rw [Layer.w, (mem_filter.mp hx).2]
        _ = T.card * 2^n := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ card
    have hgeo := Scale.geo (k+1) 2
    rw [pow_succ] at hgeo
    have hlog : 2^k ≤ L/8 := Nat.pow_log_le_self _ (by omega)
    have hM : 0 < M d := by unfold M; omega
    change forced f P < 4 * M d * L
    linarith only [hbound, congrArg (fun z => M d * z) hgeo, hM,
      Nat.mul_le_mul_left (M d) (show 8*2^k ≤ L by omega)]
  · refine lt_of_le_of_lt ?_ hf.totalWeight
    exact sum_le_sum fun x _ => by
      simpa using Nat.mul_le_mul_right (f.w x) (show P x % 2 ≤ 1 by omega)


/-- For a single row, the scaled charge is either zero or it leaves room
for the next parity contribution. This is the factor one half in §3.6. -/
theorem charge_one {w a : ℕ} (P : ℕ → ℕ) (H : ℕ)
    (legal : ∀ k < H, P k % 2 ≠ 0 → 8*w ≤ a*2^k) :
    (∑ k ∈ range H, 4 * (P k % 2 * w) * 2^(H-k)) ≤ a*2^H := by
  suffices aux : (∑ k ∈ range H, 4 * (P k % 2 * w) * 2^(H-k)) = 0 ∨
      (∑ k ∈ range H, 4 * (P k % 2 * w) * 2^(H-k)) + 8*w ≤ a*2^H by omega
  induction H with
  | zero => simp
  | succ H ih =>
    specialize ih fun k hk => legal k (by omega)
    have rescale :
        (∑ k ∈ range H, 4 * (P k % 2 * w) * 2^(H+1-k)) =
          (∑ k ∈ range H, 4 * (P k % 2 * w) * 2^(H-k)) * 2 := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      rw [show H+1-k = H-k+1 by omega, pow_succ, ← mul_assoc _ _ 2]
    rw [sum_range_succ, rescale, pow_succ, ← mul_assoc a, Nat.add_sub_cancel_left,
      pow_one]
    by_cases he : P H % 2 = 0
    · rw [he, zero_mul]
      omega
    · have hl := legal H (by omega) he
      rw [show P H % 2 = 1 by omega, one_mul]
      omega

theorem History.price {d i H : ℕ} {f : Layer} (s : History d i f H) (hi : 2 ≤ i) :
    (∑ k ∈ range H, (s.b k).n) ≤ f.n/2 + 8196*H := by
  let L := 4*i*2^H
  have pos : 0 < L := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hrow : (∑ k ∈ range H, 4 * forced f (s.P k) * 2^(H-k)) ≤ f.n * L := by
    unfold forced
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    have h := sum_le_sum (s := univ) (fun x _ =>
      charge_one (w := f.w x) (a := 4*i) (fun k => s.P k x) H
        (fun k hk => s.parity k hk x))
    simpa [L] using h
  have hcol :
      (∑ k ∈ range H, 2 * (s.b k).n * L) ≤
      ∑ k ∈ range H, (2*8196*L + 4 * forced f (s.P k) * 2^(H-k)) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have hL : L = 4*i*2^k * 2^(H-k) := by
      rw [mul_assoc (4*i), ← pow_add, Nat.add_sub_of_le hk'.le]
    rw [hL]
    linarith only [Nat.mul_le_mul_right (2^(H-k)) (s.size k hk').le]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_mul, ← mul_sum] at hcol
  have hh : 2 * (∑ k ∈ range H, (s.b k).n) ≤ f.n + 2*8196*H := by
    apply Nat.le_of_mul_le_mul_right _ pos
    linarith only [hrow, hcol]
  omega

end PST
end

-- PST.Clones
section
/-! # Regularization by 64-element fibres

The integer construction has two singleton ends. We replace each other vertex
by 64 clones. For an internal edge of multiplicity c we use a cyclic block:
the two clone labels must sum to less than 8c modulo 64. Using a sum rather
than a difference makes the adjacency condition manifestly symmetric.
-/

namespace PST.WeightedCertificate

set_option backward.isDefEq.respectTransparency false

universe a

/-- Counting a cyclic block row by translating in Fin 64. -/
theorem cyclic_sum (i : ℕ) (hi : i < 64) (c : ℕ) (hc : c ≤ 64) (z : ℕ) :
    (∑ j : Fin 64, if (i + j.val) % 64 < c then z else 0) = c * z := by
  have h : (Finset.univ.filter fun j : Fin 64 => j.val < c).card = c := by
    refine Eq.trans ?_ (Finset.card_range c)
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ h' => Fin.ext h'
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hk' hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
  calc
    _ = ∑ j : Fin 64, if j.val < c then z else 0 :=
      Fintype.sum_equiv (Equiv.addLeft (⟨i, hi⟩ : Fin 64)) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, h, smul_eq_mul]

variable {V : Type a} [Fintype V] {M : V → V → ℕ} {u v : V} {d t : ℕ}

/-- Two vertices in the endpoint set cannot have a positive incidence. -/
theorem no_end_edge (C : WeightedCertificate M u v d t) {x y : V}
    (hx : x = u ∨ x = v) (hy : y = u ∨ y = v) (hm : 0 < M x y) : False := by
  have hs := C.step x y hm
  have hu := (C.left u).mpr rfl
  have hv := (C.right v).mpr rfl
  have hd := C.dist
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

variable [DecidableEq V]

private def width (u v x : V) : ℕ := if x = u ∨ x = v then 1 else 64
private def factor (u v x : V) : ℕ := if x = u ∨ x = v then 8 else 1

private abbrev Fiber (u v : V) := Σ x : V, Fin (width u v x)

private def rel (M : V → V → ℕ) (u v : V) (x y : Fiber u v) : Prop :=
  0 < M x.1 y.1 ∧ ((x.1 = u ∨ x.1 = v) ∨ (y.1 = u ∨ y.1 = v) ∨
    (x.2.val + y.2.val) % 64 < 8 * M x.1 y.1)

private instance relDec (M : V → V → ℕ) (u v : V) : DecidableRel (rel M u v) :=
  fun _ _ => by unfold rel; infer_instance

private def cloneGraph (C : WeightedCertificate M u v d t) : SimpleGraph (Fiber u v) where
  Adj := rel M u v
  symm := by
    constructor
    intro x y h
    unfold rel at *
    rw [C.symm y.1 x.1, Nat.add_comm y.2.val x.2.val]
    exact ⟨h.1, or_left_comm.mp h.2⟩
  loopless := by
    constructor
    intro x h
    have := C.step x.1 x.1 h.1
    omega

private instance cloneDec (C : WeightedCertificate M u v d t) :
    DecidableRel (cloneGraph C).Adj := relDec M u v

private theorem block (C : WeightedCertificate M u v d t) (x : Fiber u v) (y : V) (z : ℕ) :
    (∑ j : Fin (width u v y), if rel M u v x ⟨y, j⟩ then factor u v y * z else 0) =
      (8 * factor u v x.1) * (M x.1 y * z) := by
  by_cases hm : 0 < M x.1 y
  · by_cases hx : x.1 = u ∨ x.1 = v
    · have hy : ¬(y = u ∨ y = v) := fun hy => C.no_end_edge hx hy hm
      have hm' := C.stars x.1 y hx
      have he : M x.1 y = 1 := by omega
      simp [rel, width, factor, hx, hy, he]
    · by_cases hy : y = u ∨ y = v
      · have hm' := C.stars y x.1 hy
        rw [C.symm] at hm'
        have he : M x.1 y = 1 := by omega
        simp [rel, width, factor, hx, hy, he]
      · have hi := x.2.isLt
        simp only [width, if_neg hx] at hi
        have hc := C.small x.1 y
        simp only [rel, hm, hx, hy, true_and, false_or, factor, if_false, one_mul, mul_one]
        change (∑ j : Fin (width u v y), if (x.2.val + j.val) % 64 < 8 * M x.1 y
          then z else 0) = 8 * (M x.1 y * z)
        rw [show width u v y = 64 from if_neg hy, cyclic_sum _ hi _ (by omega), Nat.mul_assoc]
  · have he : M x.1 y = 0 := by omega
    simp [rel, he]

/-- The intertwining identity, before specialization to either direction.
Use a single extra factor 8 at each endpoint instead of dividing all
internal weights by 8. -/
private theorem clone_sum (C : WeightedCertificate M u v d t) (x : Fiber u v) (z : V → ℕ) :
    (∑ y ∈ (cloneGraph C).neighborFinset x, factor u v y.1 * z y.1) =
      (8 * factor u v x.1) * ∑ y, M x.1 y * z y := by
  rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => C.block x y (z y))

private def first (u v x : V) : Fiber u v :=
  ⟨x, 0, by unfold width; split <;> decide⟩

omit [Fintype V] in
private theorem only_end {a : V} (ha : a = u ∨ a = v) (x : Fiber u v) :
    x.1 = a ↔ x = first u v a := by
  constructor
  · rcases x with ⟨x, j⟩
    intro hx
    change x = a at hx
    subst x
    have hj := j.isLt
    simp only [width, if_pos ha] at hj
    have hz : j = ⟨0, by unfold width; split <;> decide⟩ := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    exact congrArg (Sigma.mk a) hz
  · rintro rfl
    rfl

private def lift (C : WeightedCertificate M u v d t) :
    Certificate (cloneGraph C) (first u v u) (first u v v) d (8*t) where
  rank x := C.rank x.1
  w x := factor u v x.1 * C.w x.1
  tpos := Nat.mul_pos (by decide) C.tpos
  pos x := Nat.mul_pos (by unfold factor; split <;> decide) (C.pos x.1)
  bound x := C.bound x.1
  left x := (C.left x.1).trans (only_end (Or.inl rfl) x)
  right x := (C.right x.1).trans (only_end (Or.inr rfl) x)
  ends := by simp [first, factor, C.ends]
  step x y h := C.step x.1 y.1 h.1
  lower x := by
    have h := C.clone_sum x (fun y => if C.rank y + 1 = C.rank x.1 then C.w y else 0)
    rw [C.lower] at h
    simp only [mul_ite, mul_zero] at h
    rw [h]
    ring
  upper x := by
    have h := C.clone_sum x (fun y => if C.rank x.1 + 1 = C.rank y then C.w y else 0)
    rw [C.upper] at h
    simp only [mul_ite, mul_zero] at h
    rw [h]
    ring

private theorem size (u v : V) :
    Fintype.card (Fiber u v) ≤ 64 * Fintype.card V := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _x : V, 64 := by
      apply Finset.sum_le_sum
      intro x _
      rw [Fintype.card_fin]
      unfold width
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableEq V] in
/-- The simple graph of the construction. 8 is the change in scale, while
64 bounds the cost in vertices. The two distinguished vertices are singletons. -/
theorem realize (C : WeightedCertificate M u v d t) {N : ℕ} (hw : Width C.rank N) :
    ∃ (V' : Type a) (_ : Fintype V') (G : SimpleGraph V') (_ : DecidableRel G.Adj)
      (u' v' : V'), (∃ D : Certificate G u' v' d (8*t), Width D.rank (64*N)) ∧
        Fintype.card V' ≤ 64 * Fintype.card V := by
  classical
  refine ⟨Fiber u v, inferInstance, cloneGraph C, cloneDec C, first u v u, first u v v,
    ⟨lift C, ?_⟩, size u v⟩
  obtain ⟨l, hl, inj⟩ := hw
  have lt (x : Fiber u v) : x.2.val < 64 := by
    have hx := x.2.isLt
    unfold width at hx
    split at hx <;> omega
  refine ⟨fun x => 64 * l x.1 + x.2.val, fun x => by have := hl x.1; have := lt x; dsimp only; omega, ?_⟩
  rintro ⟨x,p⟩ ⟨y,q⟩ hr he
  have h1 : p.val < 64 := lt ⟨x,p⟩
  have h2 : q.val < 64 := lt ⟨y,q⟩
  change 64 * l x + p.val = 64 * l y + q.val at he
  obtain rfl : x = y := inj x y hr (by omega)
  exact congrArg (Sigma.mk x) (Fin.ext (by omega))

end PST.WeightedCertificate
end

-- PST.Coins
section
/-!
# Labeled dyadic coins

A coin is a label, not a value: different pairs from the same row are still
different coins. The greedy invariant describes what is left of the target
after processing a denomination. It controls multiplicities when a consecutive
interval of denominations is available.
-/
namespace PST.Coins
open Finset

variable {α : Type*} {w : α → ℕ} {S T : Finset α} {n k y : ℕ}

/-- If a coin is left unused, the selected coins strictly below its denomination
have total value less than the unused coin. -/
def Greedy (w : α → ℕ) (S T : Finset α) : Prop :=
  ∀ a ∈ S, a ∉ T → (∑ b ∈ T.filter (fun b => w b < w a), w b) < w a

/-- Selection by descending value. The modulus drops to the current maximum
denomination whenever a coin is skipped. -/
theorem select (hw : ∀ a ∈ S, w a ∣ 2 ^ n)
    (hle : y ≤ ∑ a ∈ S, w a) (hmod : y ≡ (∑ a ∈ S, w a) [MOD 2 ^ n]) :
    ∃ T ⊆ S, (∑ a ∈ T, w a) = y ∧ Greedy w S T := by
  classical
  induction S using Finset.strongInductionOn generalizing n y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have : y = 0 := by simpa using hle
      exact ⟨∅, Subset.rfl, by simp [this], by simp [Greedy]⟩
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image w hS
    have he := S.sum_erase_add w ha
    have hss := erase_ssubset ha
    by_cases hfit : w a ≤ y
    · have hrest : y - w a ≤ ∑ b ∈ S.erase a, w b := by omega
      have hm : y - w a ≡ (∑ b ∈ S.erase a, w b) [MOD 2 ^ n] := by
        apply Nat.ModEq.add_right_cancel' (w a)
        rwa [Nat.sub_add_cancel hfit, he]
      obtain ⟨T, ht, hy, hg⟩ := ih _ hss
        (fun b hb => hw b (mem_of_mem_erase hb)) hrest hm
      have haT : a ∉ T := fun h => (notMem_erase _ _) (ht h)
      refine ⟨insert a T, insert_subset ha (ht.trans (erase_subset a S)), ?_, ?_⟩
      · rw [sum_insert haT, hy]; omega
      · intro b hb hbt
        have hba : b ≠ a := fun h => hbt (mem_insert.mpr (.inl h))
        have hbn : b ∉ T := fun h => hbt (mem_insert_of_mem h)
        rw [filter_insert, if_neg (not_lt.mpr (hmax b hb))]
        exact hg b (mem_erase.mpr ⟨hba, hb⟩) hbn
    · obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hw a ha)
      have hrest : ∀ b ∈ S.erase a, w b ∣ 2 ^ m := by
        intro b hb
        have hbS := mem_of_mem_erase hb
        obtain ⟨p, _, hp⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hw b hbS)
        have hpm := hmax b hbS
        rw [hp, hm] at hpm
        rw [hp]
        exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpm)
      have hsmall : y ≡ (∑ b ∈ S.erase a, w b) [MOD w a] := by
        have h := hmod.of_dvd (hw a ha)
        rw [← he] at h
        exact h.trans Nat.add_modEq_right
      have hle' := hsmall.le_of_lt_add (by omega)
      rw [hm] at hsmall
      obtain ⟨T, ht, hy, hg⟩ := ih _ hss hrest hle' hsmall
      refine ⟨T, ht.trans (erase_subset a S), hy, ?_⟩
      intro b hb hbt
      by_cases hba : b = a
      · subst b
        exact lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ T)) (by omega)
      exact hg b (mem_erase.mpr ⟨hba, hb⟩) hbt

/-- In particular we can correct just the residue of the coin total. -/
theorem residue (hw : ∀ a ∈ S, w a ∣ 2 ^ n) :
    ∃ T ⊆ S, (∑ a ∈ T, w a) = (∑ a ∈ S, w a) % 2 ^ n ∧ Greedy w S T :=
  select hw (Nat.mod_le _ _) (Nat.mod_modEq _ _)

/-- When all higher denominations below the modulus are present, the
selected mass strictly below the given denomination is smaller than it. -/
theorem Greedy.tail_lt (hg : Greedy w S T)
    (hlt : (∑ b ∈ T, w b) < 2 ^ n) (hkn : k ≤ n)
    (hfull : ∀ j, k ≤ j → j < n → ∃ a ∈ S, w a = 2 ^ j) :
    (∑ b ∈ T.filter (fun b => w b < 2 ^ k), w b) < 2 ^ k := by
  classical
  refine Nat.decreasingInduction'
    (P := fun j => (∑ b ∈ T.filter (fun b => w b < 2 ^ j), w b) < 2 ^ j)
    ?_ hkn (lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ T)) hlt)
  intro j hj hkj ih
  obtain ⟨a, ha, he⟩ := hfull j hkj hj
  by_cases haT : a ∈ T
  · have hpow : 0 < 2 ^ j := Nat.pow_pos (by decide)
    rw [pow_succ] at ih
    have hsub : insert a (T.filter (fun b => w b < 2 ^ j)) ⊆
        T.filter (fun b => w b < 2 ^ j * 2) := by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact mem_filter.mpr ⟨haT, by omega⟩
      obtain ⟨hbT, hb'⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hbT, by omega⟩
    have hsum := lt_of_le_of_lt (sum_le_sum_of_subset (f := w) hsub) ih
    rw [sum_insert (by simp [he])] at hsum
    omega
  · simpa only [he] using hg a ha haT

/-- This is the bound used in the rich-row case: at most one selected
pair in the whole denomination, regardless of the number of rows. -/
theorem greedy_card_le_one (hg : Greedy w S T)
    (hlt : (∑ b ∈ T, w b) < 2 ^ n) (hkn : k < n)
    (hfull : ∀ j, k < j → j < n → ∃ a ∈ S, w a = 2 ^ j) :
    (T.filter (fun b => w b = 2 ^ k)).card ≤ 1 := by
  classical
  have htail := hg.tail_lt hlt (k := k + 1) hkn hfull
  rw [pow_succ] at htail
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨haT, ha'⟩ := mem_filter.mp ha
  obtain ⟨hbT, hb'⟩ := mem_filter.mp hb
  by_contra hab
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hsub : ({a, b} : Finset α) ⊆ T.filter (fun z => w z < 2 ^ k * 2) := by
    apply insert_subset (mem_filter.mpr ⟨haT, by omega⟩)
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hbT, by omega⟩)
  have hsum := lt_of_le_of_lt (sum_le_sum_of_subset (f := w) hsub) htail
  rw [sum_insert (by simp [hab]), sum_singleton] at hsum
  omega

/-- Partition a finite family of labeled coins of value dividing 2^n into
k disjoint groups each of value exactly 2^n. -/
theorem partition (hw : ∀ a ∈ S, w a ∣ 2 ^ n)
    (htotal : (∑ a ∈ S, w a) = k * 2 ^ n) :
    ∃ B : Fin k → Finset α, (∀ i, (∑ a ∈ B i, w a) = 2 ^ n) ∧
      (∀ a, a ∈ S ↔ ∃ i, a ∈ B i) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro a
    constructor
    · intro ha
      have hpos := Nat.pos_of_dvd_of_pos (hw a ha) (Nat.pow_pos (by decide))
      have h := single_le_sum_of_canonicallyOrdered (f := w) ha
      rw [htotal, zero_mul] at h
      omega
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ k ih =>
    rw [Nat.succ_mul] at htotal
    have hle : 2 ^ n ≤ ∑ a ∈ S, w a := by omega
    have hm : 2 ^ n ≡ (∑ a ∈ S, w a) [MOD 2 ^ n] := by
      rw [htotal]
      exact (dvd_refl _).modEq_zero_nat.trans
        ((Nat.dvd_add (Nat.dvd_mul_left _ _) (dvd_refl _)).zero_modEq_nat)
    obtain ⟨T, ht, hy, _⟩ := select hw hle hm
    have hrest : (∑ a ∈ S \ T, w a) = k * 2 ^ n := by
      have := sum_sdiff (f := w) ht
      omega
    obtain ⟨B, hB, hcov, hdis⟩ :=
      ih (S := S \ T) (fun a ha => hw a (mem_sdiff.mp ha).1) hrest
    have hsep (i : Fin k) : Disjoint T (B i) := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_sdiff.mp ((hcov a).mpr ⟨i, hb⟩)).2 ha
    refine ⟨Fin.cons T B, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hB i
    · intro a
      simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ← hcov, mem_sdiff]
      constructor
      · intro ha
        by_cases h : a ∈ T
        · exact .inl h
        exact .inr ⟨ha, h⟩
      · rintro (h | h)
        · exact ht h
        exact h.1
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [hsep, fun i => (hsep i).symm]
      exact hdis _ _


variable {L : ℕ}

/-- Weight of the bin with index i. The domain of interest is just S. -/
def load (S : Finset α) (w : α → ℕ) (B : α → Fin k) (i : Fin k) : ℕ :=
  ∑ a ∈ S, if B a = i then w a else 0

theorem sum_load (S : Finset α) (w : α → ℕ) (B : α → Fin k) :
    ∑ i, load S w B i = ∑ a ∈ S, w a := by
  unfold load
  rw [sum_comm]
  simp

/-- One package is either a single large item, or a set of small items
whose total value is exactly the modulus. -/
private theorem package (hs : S.Nonempty)
    (hw : ∀ a ∈ S, 0 < w a ∧ 2*w a ≤ L ∧ (w a ∣ 2 ^ n ∨ 2 ^ n ∣ w a))
    (hl : 2 * 2 ^ n ≤ L) (hu : 2 ^ n ∣ ∑ a ∈ S, w a) :
    ∃ T ⊆ S, T.Nonempty ∧ 2 ^ n ∣ (∑ a ∈ T, w a) ∧ 2 * (∑ a ∈ T, w a) ≤ L := by
  by_cases h : ∀ a ∈ S, w a ∣ 2 ^ n
  · obtain ⟨a, ha⟩ := hs
    have hpos := lt_of_lt_of_le (hw a ha).1 (single_le_sum_of_canonicallyOrdered ha)
    have hle := Nat.le_of_dvd hpos hu
    obtain ⟨T, ht, hy, _⟩ := select h hle ((dvd_refl _).modEq_zero_nat.trans hu.zero_modEq_nat)
    refine ⟨T, ht, ?_, by rw [hy], by rwa [hy]⟩
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
    rw [he, sum_empty] at hy
    omega
  · push_neg at h
    obtain ⟨a, ha, hn⟩ := h
    have hm := (hw a ha).2
    exact ⟨{a}, singleton_subset_iff.mpr ha, singleton_nonempty a,
      by simpa using hm.2.resolve_left hn, by simpa using hm.1⟩

/-- Packing without a matching theorem. Each item is at most half a bin.
The total is at most half the volume, and the sum in *every* bin must be a
multiple of 2^n. Build the packages and assign them in the same induction. -/
theorem pack (hk : 0 < k)
    (hw : ∀ a ∈ S, 0 < w a ∧ 2*w a ≤ L ∧ (w a ∣ 2 ^ n ∨ 2 ^ n ∣ w a))
    (hl : 2 * 2 ^ n ≤ L) (hu : 2 ^ n ∣ ∑ a ∈ S, w a)
    (hvol : 2 * (∑ a ∈ S, w a) ≤ k * L) :
    ∃ B : α → Fin k, ∀ i, load S w B i ≤ L ∧ 2 ^ n ∣ load S w B i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => ⟨0, hk⟩, by simp [load]⟩
    obtain ⟨T, ht, hn, hmult, hsize⟩ := package hS hw hl hu
    have he := sum_sdiff (f := w) ht
    have hd : 2 ^ n ∣ ∑ a ∈ S \ T, w a := by
      rw [Nat.dvd_add_iff_left hmult, he]
      exact hu
    have hv : 2 * (∑ a ∈ S \ T, w a) ≤ k * L := by omega
    obtain ⟨B, hB⟩ := ih _ (sdiff_ssubset ht hn)
      (fun a ha => hw a (mem_sdiff.mp ha).1) hd hv
    have hlight : (∑ i, 2*load (S \ T) w B i) ≤ ∑ _ : Fin k, L := by
      rw [← mul_sum, sum_load]
      simpa using hv
    obtain ⟨j, _, hj⟩ := exists_le_of_sum_le ⟨⟨0, hk⟩, mem_univ _⟩ hlight
    let B' := fun a => if a ∈ T then j else B a
    refine ⟨B', fun i => ?_⟩
    have heq : load S w B' i = load (S \ T) w B i +
        (if j = i then (∑ a ∈ T, w a) else 0) := by
      unfold load
      rw [← sum_sdiff ht]
      congr 1
      · apply sum_congr rfl
        intro a ha
        simp [B', (mem_sdiff.mp ha).2]
      · by_cases hji : j = i
        · rw [if_pos hji]
          apply sum_congr rfl
          intro a ha
          simp [B', ha, hji]
        · rw [if_neg hji]
          apply sum_eq_zero
          intro a ha
          simp [B', ha, hji]
    rw [heq]
    by_cases hji : j = i
    · subst i
      rw [if_pos rfl]
      exact ⟨by omega, Nat.dvd_add (hB j).2 hmult⟩
    · rw [if_neg hji, add_zero]
      exact hB i

section Rows
variable {V : Type*} [Fintype V] {P f : V → ℕ}

/-- Coin labels for the entries of each row. -/
abbrev Label (V : Type*) := Σ _ : V, ℕ

def copies (m : V → ℕ) : Finset (Label V) :=
  univ.sigma (fun v => range (m v))

@[simp] theorem mem_copies {m : V → ℕ} {z : Label V} :
    z ∈ copies m ↔ z.2 < m z.1 := by
  simp [copies]

theorem sum_copies (m f : V → ℕ) :
    (∑ z ∈ copies m, f z.1) = ∑ v, m v * f v := by
  simp [copies, sum_sigma]

theorem card_copies [DecidableEq V] (m : V → ℕ) (v : V) :
    ((copies m).filter (fun z => z.1 = v)).card = m v := by
  rw [card_filter, copies, sum_sigma]
  rw [sum_eq_single v]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Count available pairs in the rows strictly below u. -/
def available (f P : V → ℕ) (n : ℕ) (v : V) : ℕ :=
  if f v < 2 ^ n then P v / 2 else 0

def RichAbove (f P : V → ℕ) (n : ℕ) (v : V) : Prop :=
  ∀ j, f v < 2 ^ j → 2 ^ j < 2 ^ n → ∃ x, f x = 2 ^ j ∧ 2 ≤ P x

theorem take_pairs (P : V → ℕ) (n : ℕ) (hf : ∀ v, ∃ j : ℕ, f v = 2 ^ j) :
    ∃ q : V → ℕ,
      (∑ v, q v * f v) = (∑ v, available f P n v * f v) % 2 ^ n ∧
      (∀ v, q v ≤ available f P n v) ∧
      ∀ v, f v < 2 ^ n → RichAbove f P n v → q v ≤ 1 := by
  classical
  let m := available f P n
  let w := fun z : Label V => f z.1
  have hw : ∀ z ∈ copies m, w z ∣ 2 ^ n := by
    intro z hz
    obtain ⟨j, hj⟩ := hf z.1
    have hlt : f z.1 < 2 ^ n := by
      by_contra h
      simp [m, available, h] at hz
    rw [hj] at hlt
    change f z.1 ∣ 2 ^ n
    rw [hj]
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlt.le)
  obtain ⟨T, ht, hy, hg⟩ := residue hw
  let q := fun v => (T.filter (fun z => z.1 = v)).card
  refine ⟨q, ?_, ?_, ?_⟩
  · have h := sum_fiberwise' T (fun z => z.1) f
    simp at h
    rw [show (∑ v, q v * f v) = (∑ z ∈ T, w z) from h, hy]
    exact congrArg (· % 2 ^ n) (sum_copies m f)
  · intro v
    have h := card_le_card (filter_subset_filter (p := fun z : Label V => z.1 = v) ht)
    exact le_trans h (card_copies m v).le
  · intro v hv hfull
    obtain ⟨j, hj⟩ := hf v
    rw [hj] at hv
    have hjn := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hv
    have hlt : (∑ z ∈ T, w z) < 2 ^ n := by
      rw [hy]
      exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hpres : ∀ p, j < p → p < n → ∃ z ∈ copies m, w z = 2 ^ p := by
      intro p hjp hpn
      have hp : (2:ℕ) ^ p < 2 ^ n :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hpn
      obtain ⟨x, hx, hxP⟩ := hfull p (by
        rw [hj]
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hjp) hp
      refine ⟨⟨x, 0⟩, ?_, hx⟩
      simp [m, available, hx, hp]
      omega
    refine le_trans (card_le_card ?_) (greedy_card_le_one hg hlt hjn hpres)
    intro z hz
    obtain ⟨hzT, he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzT, (congrArg f he).trans hj⟩

/-- Distribute m(v) labeled copies of weight f(v), respecting capacity
and divisibility per column. -/
theorem pack_rows {m : V → ℕ} (hk : 0 < k)
    (hf : ∀ v, ∃ j : ℕ, f v = 2 ^ j)
    (hw : ∀ v, 0 < m v → 2 * f v ≤ L)
    (hl : 2 * 2 ^ n ≤ L) (hu : 2 ^ n ∣ ∑ v, m v * f v)
    (hvol : 2 * (∑ v, m v * f v) ≤ k * L) :
    ∃ A : V → Fin k → ℕ,
      (∀ i, (∑ v, A v i * f v) ≤ L ∧ 2 ^ n ∣ ∑ v, A v i * f v) ∧
      ∀ v, ∑ i, A v i = m v := by
  classical
  let w := fun z : Label V => f z.1
  have hitem : ∀ z ∈ copies m, 0 < w z ∧ 2 * w z ≤ L ∧ (w z ∣ 2 ^ n ∨ 2 ^ n ∣ w z) := by
    intro z hz
    obtain ⟨j, hj⟩ := hf z.1
    have hm := mem_copies.mp hz
    refine ⟨?_, hw z.1 (by omega), ?_⟩
    · simp only [w, hj]
      exact Nat.pow_pos (by decide)
    · simp only [w, hj]
      rcases le_total j n with h | h
      · exact .inl (pow_dvd_pow 2 h)
      · exact .inr (pow_dvd_pow 2 h)
  rw [← sum_copies m f] at hu hvol
  obtain ⟨B, hB⟩ := pack hk hitem hl hu hvol
  let A := fun v i => load ((copies m).filter fun z => z.1 = v) (fun _ => 1) B i
  refine ⟨A, ?_, ?_⟩
  · intro i
    have he : (∑ v, A v i * f v) = load (copies m) w B i := by
      unfold load
      rw [← sum_fiberwise (copies m) (fun z => z.1)]
      apply sum_congr rfl
      intro v _
      unfold A load
      rw [sum_mul]
      apply sum_congr rfl
      intro z hz
      by_cases hzi : B z = i <;> simp [hzi, w, (mem_filter.mp hz).2]
    rw [he]
    exact hB i
  · intro v
    unfold A
    rw [sum_load]
    simpa using card_copies m v

private theorem corrected_dvd {q : V → ℕ}
    (hf : ∀ v, ∃ j : ℕ, f v = 2 ^ j)
    (htot : 2 * 2 ^ n ∣ ∑ v, P v * f v)
    (hq : (∑ v, q v * f v) = (∑ v, available f P n v * f v) % 2 ^ n) :
    2 * 2 ^ n ∣ ∑ v, (P v % 2 + 2*q v) * f v := by
  let high := fun v => if f v < 2 ^ n then 0 else P v / 2
  have hhigh : 2 ^ n ∣ ∑ v, high v * f v := by
    apply dvd_sum
    intro v _
    by_cases h : f v < 2 ^ n
    · simp [high, h]
    obtain ⟨j, hj⟩ := hf v
    have hle : 2 ^ n ≤ f v := le_of_not_gt h
    rw [hj] at hle
    exact dvd_mul_of_dvd_right (by
      rw [hj]
      exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)) _
  have hsplit : (∑ v, P v * f v) =
      (∑ v, P v % 2 * f v) + 2 * (∑ v, available f P n v * f v) + 2 * (∑ v, high v * f v) := by
    simp only [mul_sum, ← sum_add_distrib, ← Nat.mul_assoc, ← Nat.add_mul]
    apply sum_congr rfl
    intro v _
    by_cases h : f v < 2 ^ n <;> simp [available, high, h, Nat.mod_add_div]
  rw [hsplit, ← Nat.dvd_add_iff_left (Nat.mul_dvd_mul_left 2 hhigh)] at htot
  simp only [Nat.add_mul, sum_add_distrib, Nat.mul_assoc, ← mul_sum, hq]
  have h := (Nat.mod_modEq (∑ v, available f P n v * f v) (2 ^ n)).mul_left' 2
  exact Nat.modEq_zero_iff_dvd.mp ((h.add_left _).trans htot.modEq_zero_nat)

/-- Section 3.3: a simultaneous correction and packing of all compulsory tokens.
Row counts have the prescribed parity, and bin remainders are multiples of
twice the cutoff. Below the cutoff, a row whose higher denominations can all
supply pairs uses at most three tokens. -/
theorem correct_and_pack
    (hf : ∀ v, ∃ j : ℕ, f v = 2 ^ j)
    (hw : ∀ v, P v % 2 ≠ 0 → 2 * f v ≤ L)
    (hk : 0 < k) (hl : 4 * 2 ^ n ≤ L)
    (hd : 2 * 2 ^ n ∣ L) (htot : 2 * 2 ^ n ∣ ∑ v, P v * f v)
    (hvol : 4 * 2 ^ n + 2 * (∑ v, P v % 2 * f v) ≤ k * L) :
    ∃ (A : V → Fin k → ℕ) (R : Fin k → ℕ),
      (∀ i, R i ≤ L ∧ 2 * 2 ^ n ∣ R i ∧ (∑ v, A v i * f v) + R i = L) ∧
      (∀ v, (∑ i, A v i) ≤ P v ∧ (∑ i, A v i) % 2 = P v % 2 ∧
        (2 ^ n ≤ f v → (∑ i, A v i) = P v % 2) ∧
        (f v < 2 ^ n → RichAbove f P n v → (∑ i, A v i) ≤ 3)) := by
  obtain ⟨q, hq, hqle, hqrich⟩ := take_pairs P n hf
  let m := fun v => P v % 2 + 2 * q v
  have hsmall (v) (h : 2 ^ n ≤ f v) : q v = 0 := by
    simpa [available, not_lt.mpr h] using hqle v
  have hitem : ∀ v, 0 < m v → 2 * f v ≤ L := by
    intro v hm
    by_cases h : 2 ^ n ≤ f v
    · apply hw
      unfold m at hm
      have := hsmall v h
      omega
    · omega
  have hmass : 2 * (∑ v, m v * f v) ≤ k * L := by
    have hlt : (∑ v, q v * f v) < 2 ^ n :=
      hq.symm ▸ Nat.mod_lt _ (Nat.pow_pos (by decide))
    simp only [m, Nat.add_mul, sum_add_distrib, Nat.mul_assoc, ← mul_sum]
    omega
  have hdiv := corrected_dvd hf htot hq
  rw [← pow_succ'] at hdiv
  obtain ⟨A, hcol, hrow⟩ := pack_rows hk hf hitem (by rw [pow_succ']; omega) hdiv hmass
  refine ⟨A, fun i => L - ∑ v, A v i * f v, ?_, ?_⟩
  · intro i
    obtain ⟨hle, hdv⟩ := hcol i
    rw [pow_succ'] at hdv
    exact ⟨Nat.sub_le _ _, Nat.dvd_sub hd hdv, Nat.add_sub_of_le hle⟩
  · intro v
    rw [hrow]
    unfold m
    have h := hqle v
    by_cases hv : 2 ^ n ≤ f v
    · have := hsmall v hv
      refine ⟨by omega, by omega, fun _ => by omega, fun h _ => by omega⟩
    · simp only [available, if_pos (not_le.mp hv)] at h
      exact ⟨by omega, by omega, fun h => by omega, fun hlt hfull => by
        have := hqrich v hlt hfull
        omega⟩

end Rows
end PST.Coins
end

-- PST.Compress
section
/-!
# Arithmetic of transfer times

Instead of computing a Bézout combination of all spectral gaps, choose the
smallest positive integer g for which gπ/τ is an algebraic integer. Division
with remainder shows it divides every signed gap index.
-/

namespace PST
namespace Time

private theorem integer_scale {r : ℝ} {m : ℤ} (ho : Odd m) (hi : IsIntegral ℤ (r * (m:ℝ))) :
    ∃ g : ℤ, 0 < g ∧ Odd g ∧ IsIntegral ℤ (r * (g:ℝ)) ∧
      ∀ k : ℤ, IsIntegral ℤ (r * (k:ℝ)) → g ∣ k := by
  have hm : m ≠ 0 := by obtain ⟨z, hz⟩ := ho; omega
  let p (k : ℤ) := 0 < k ∧ IsIntegral ℤ (r * (k:ℝ))
  have ex : ∃ k, p k := by
    by_cases hp : 0 < m
    · exact ⟨m, hp, hi⟩
    · exact ⟨-m, by omega, by simpa using hi.neg⟩
  obtain ⟨g, ⟨hg, hgi⟩, hgmin⟩ := Int.exists_least_of_bdd
    (P := p) ⟨0, fun _ h => h.1.le⟩ ex
  have hd : ∀ k : ℤ, IsIntegral ℤ (r * (k:ℝ)) → g ∣ k := by
    intro k hk
    apply Int.dvd_of_emod_eq_zero
    by_contra hn
    have hm0 := Int.emod_nonneg k hg.ne'
    have hmg := Int.emod_lt_of_pos k hg
    apply not_le_of_gt hmg (hgmin (k % g) ⟨by omega, ?_⟩)
    have hq : IsIntegral ℤ ((k / g : ℤ) : ℝ) := isIntegral_algebraMap
    rw [Int.emod_def]
    push_cast
    rw [mul_sub, ← mul_assoc]
    exact hk.sub (hgi.mul hq)
  refine ⟨g, hg, ?_, hgi, hd⟩
  obtain ⟨k, hk⟩ := hd m hi
  exact (Int.odd_mul.mp (hk ▸ ho)).1

private theorem dichotomy {δ : ℝ} (hp : 0 < δ) (hi : IsIntegral ℤ δ)
    (hr : ∃ q : ℚ, δ^2 = (q:ℝ)) : δ = 1 ∨ Real.sqrt 2 ≤ δ := by
  obtain ⟨q, hq⟩ := hr
  have hi' := hi.pow 2
  rw [hq] at hi'
  have hiq : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp hi'
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiq
  have hz' : δ^2 = (z:ℝ) := by rw [hq, ← hz]; simp
  have hzp : (0:ℝ) < (z:ℝ) := hz' ▸ sq_pos_of_pos hp
  have zp : (0:ℤ) < z := by exact_mod_cast hzp
  by_cases h : z = 1
  · left
    rw [h, Int.cast_one] at hz'
    nlinarith
  · right
    apply Real.sqrt_le_iff.mpr
    rw [hz']
    exact ⟨hp.le, by exact_mod_cast (show (2:ℤ) ≤ z by omega)⟩

private theorem square_rational {S : Finset ℝ} {θ₀ δ : ℝ} (h0 : θ₀ ∈ S)
    (h1 : ∃ θ ∈ S, θ ≠ θ₀)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hgap : ∀ x ∈ S, ∃ k : ℤ, x - θ₀ = δ * (k:ℝ)) :
    ∃ q : ℚ, δ^2 = (q:ℝ) := by
  classical
  choose! k hk using hgap
  obtain ⟨q, hq⟩ := hRat
  let r : ℚ := ∑ x ∈ S, ∑ y ∈ S, ((k x:ℚ) - (k y:ℚ))^2
  have hp : 0 < (q:ℝ) := by
    rw [← hq]
    apply Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _)
    obtain ⟨z, hz, hne⟩ := h1
    exact ⟨z, hz, Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨θ₀, h0, sq_pos_of_ne_zero
      (sub_ne_zero.mpr hne)⟩⟩
  have hr : (q:ℝ) = δ^2 * (r:ℝ) := by
    rw [← hq]
    unfold r
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have he : x-y = δ*((k x:ℝ)-(k y:ℝ)) := by rw [mul_sub, ← hk _ hx, ← hk _ hy]; ring
    rw [he, mul_pow]
  have hr0 : (r:ℝ) ≠ 0 := by intro he; rw [hr, he, mul_zero] at hp; exact lt_irrefl _ hp
  exact ⟨q/r, by rw [Rat.cast_div, eq_div_iff hr0, hr]⟩

end Time

private theorem time_cases {S : Finset ℝ} {θ₀ τ : ℝ}
    (ht : 0 < τ) (h0 : θ₀ ∈ S)
    (hInt : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hm : ∀ θ ∈ S, ∃ k : ℤ, τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (ho : ∃ θ ∈ S, ∃ k : ℤ, Odd k ∧ τ * (θ - θ₀) = Real.pi * (k : ℝ)) :
    ∃ t : ℝ, 0 < t ∧ (t ≤ Real.pi / Real.sqrt 2 ∨
      (t = Real.pi ∧ ∀ θ ∈ S, ∃ k : ℤ, θ - θ₀ = (k:ℝ))) ∧ ∀ θ ∈ S,
      ∃ k : ℤ, (τ - t) * (θ - θ₀) = 2 * Real.pi * (k : ℝ) := by
  let r := Real.pi / τ
  have compute (x : ℝ) (k : ℤ) (hk : τ * (x - θ₀) = Real.pi * (k:ℝ)) :
      x - θ₀ = r * (k:ℝ) := by
    unfold r
    rw [div_mul_eq_mul_div, eq_div_iff ht.ne', mul_comm, hk]
  obtain ⟨z, hz, m, ho, he⟩ := ho
  have hm' : m ≠ 0 := by obtain ⟨w, hw⟩ := ho; omega
  have hne : z ≠ θ₀ := by
    intro h
    rw [h, sub_self, mul_zero] at he
    exact (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm')) he.symm
  have him : IsIntegral ℤ (r * (m:ℝ)) := by
    rw [← compute z m he]
    exact (hInt z hz).sub (hInt _ h0)
  obtain ⟨g, hg, ⟨a, ha⟩, hgi, hd⟩ := Time.integer_scale ho him
  let δ := r * (g:ℝ)
  have gap (x : ℝ) (hx : x ∈ S) : ∃ b : ℤ, x - θ₀ = δ * (b:ℝ) := by
    obtain ⟨k, hk⟩ := hm x hx
    have hi : IsIntegral ℤ (r * (k:ℝ)) := by
      rw [← compute x k hk]
      exact (hInt _ hx).sub (hInt _ h0)
    obtain ⟨b, hb⟩ := hd k hi
    exact ⟨b, by rw [compute _ _ hk, hb, Int.cast_mul, ← mul_assoc]⟩
  have hp : 0 < δ := mul_pos (div_pos Real.pi_pos ht) (Int.cast_pos.mpr hg)
  refine ⟨Real.pi / δ, div_pos Real.pi_pos hp, ?_, ?_⟩
  · rcases Time.dichotomy hp hgi (Time.square_rational h0 ⟨z, hz, hne⟩ hRat gap) with he | he
    · right
      simp only [he, div_one, one_mul] at gap ⊢
      exact ⟨trivial, gap⟩
    · exact Or.inl (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) he)
  intro θ hθ
  obtain ⟨b, hb⟩ := gap θ hθ
  have heq : τ * δ = Real.pi * (g:ℝ) := by
    unfold δ r
    field_simp
  refine ⟨a*b, ?_⟩
  rw [hb, sub_mul, ← mul_assoc, heq, ← mul_assoc, div_mul_cancel₀ _ hp.ne', ha]
  push_cast
  ring


/-- A positive transfer time can be shortened to at most π without changing
any relative phase on the spectral support. The hypothesis hRat concerns
the support as a set, not the list including eigenvalue multiplicities. -/
theorem compressTime {S : Finset ℝ} {θ₀ τ : ℝ}
    (ht : 0 < τ) (h0 : θ₀ ∈ S)
    (hInt : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hm : ∀ θ ∈ S, ∃ k : ℤ, τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (ho : ∃ θ ∈ S, ∃ k : ℤ, Odd k ∧ τ * (θ - θ₀) = Real.pi * (k : ℝ)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi ∧ ∀ θ ∈ S,
      ∃ k : ℤ, (τ - t) * (θ - θ₀) = 2 * Real.pi * (k : ℝ) := by
  obtain ⟨t, h, hcase, H⟩ := time_cases ht h0 hInt hRat hm ho
  refine ⟨t, h, ?_, H⟩
  rcases hcase with hl | he
  · exact hl.trans (div_le_self Real.pi_pos.le (by
      have h' := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]))
  · exact he.1.le


/-- With the mod-two obstruction, the time bound improves to π/√2. -/
theorem compressTimeStrong {S : Finset ℝ} {θ₀ τ : ℝ}
    (ht : 0 < τ) (h0 : θ₀ ∈ S)
    (hInt : ∀ θ ∈ S, IsIntegral ℤ θ)
    (hRat : ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x - y)^2) = (q : ℝ))
    (hm : ∀ θ ∈ S, ∃ k : ℤ, τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (ho : ∃ θ ∈ S, ∃ k : ℤ, Odd k ∧ τ * (θ - θ₀) = Real.pi * (k : ℝ))
    (noPi : (∀ θ ∈ S, ∃ k : ℤ, θ - θ₀ = (k : ℝ)) →
      (∀ θ ∈ S, ∃ k : ℤ, (τ - Real.pi) * (θ - θ₀) = 2*Real.pi*(k : ℝ)) → False) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi / Real.sqrt 2 ∧ ∀ θ ∈ S,
      ∃ k : ℤ, (τ - t) * (θ - θ₀) = 2 * Real.pi * (k : ℝ) := by
  obtain ⟨t, h, hcase, H⟩ := time_cases ht h0 hInt hRat hm ho
  rcases hcase with hl | ⟨rfl, hs⟩
  · exact ⟨t, h, hl, H⟩
  · exact (noPi hs H).elim

end PST
end

-- PST.Geometry
section
/-!
# Geometry forced by a certificate

The two weighted neighbour identities are positive in every nonterminal
direction. They supply walks to both ends. Since an edge changes rank by
exactly one, these walks are shortest and their lengths sum to d.
-/

namespace PST.Certificate

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A rank which decreases at some neighbour of each non-root vertex yields
walks to its unique root. This is used in both directions. -/
private theorem descend (r : V → ℕ) {a : V} (unique : ∀ x, r x = 0 ↔ x = a)
    (down : ∀ x, 0 < r x → ∃ y, G.Adj x y ∧ r y + 1 = r x) (x : V) :
    ∃ p : G.Walk x a, p.length = r x := by
  induction h : r x generalizing x with
  | zero =>
    have := (unique x).mp h
    subst x
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hr⟩ := down x (by omega)
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨.cons hy p, by simp [hp]⟩

variable [Fintype V] [DecidableRel G.Adj] {u v : V} {d t : ℕ} (C : Certificate G u v d t)

theorem lowerNeighbor (x : V) (h : 0 < C.rank x) :
    ∃ y, G.Adj x y ∧ C.rank y + 1 = C.rank x := by
  by_contra! no
  have hz : t * C.rank x * C.w x = 0 := by
    rw [← C.lower]
    exact Finset.sum_eq_zero fun y hy => if_neg (no y ((G.mem_neighborFinset x y).mp hy))
  exact (Nat.mul_pos (Nat.mul_pos C.tpos h) (C.pos x)).ne' hz

theorem upperNeighbor (x : V) (h : C.rank x < d) :
    ∃ y, G.Adj x y ∧ C.rank x + 1 = C.rank y := by
  by_contra! no
  have hz : t * (d - C.rank x) * C.w x = 0 := by
    rw [← C.upper]
    exact Finset.sum_eq_zero fun y hy => if_neg (no y ((G.mem_neighborFinset x y).mp hy))
  exact (Nat.mul_pos (Nat.mul_pos C.tpos (Nat.sub_pos_of_lt h)) (C.pos x)).ne' hz

theorem walkLeft (x : V) : ∃ p : G.Walk x u, p.length = C.rank x :=
  descend C.rank C.left C.lowerNeighbor x

theorem walkRight (x : V) : ∃ p : G.Walk x v, p.length = d - C.rank x := by
  apply descend (fun y => d - C.rank y)
  · intro y
    rw [← C.right y]
    have := C.bound y
    omega
  · intro y hy
    obtain ⟨z, hz, hstep⟩ := C.upperNeighbor y (by omega)
    exact ⟨z, hz, by omega⟩

theorem walkBound {x y : V} (p : G.Walk x y) : C.rank x ≤ C.rank y + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.length_cons]
    have := C.step _ _ h
    omega

include C

theorem connected : G.Connected := by
  letI : Nonempty V := ⟨u⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, _⟩ := C.walkLeft x
  obtain ⟨q, _⟩ := C.walkLeft y
  exact ⟨p.append q.reverse⟩

/-- Layers agree with distance from the transmitting vertex. -/
theorem distLeft (x : V) : G.dist u x = C.rank x := by
  rw [dist_comm]
  obtain ⟨p, hp⟩ := C.walkLeft x
  obtain ⟨q, hq⟩ := C.connected.exists_walk_length_eq_dist x u
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  simpa only [hq, (C.left u).mpr rfl, zero_add] using C.walkBound q

/-- Layers also determine distance from the receiving vertex. -/
theorem distRight (x : V) : G.dist x v = d - C.rank x := by
  obtain ⟨p, hp⟩ := C.walkRight x
  obtain ⟨q, hq⟩ := C.connected.exists_walk_length_eq_dist v x
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  have h := C.walkBound q
  rw [(C.right v).mpr rfl, hq, dist_comm] at h
  omega

theorem distance : G.dist u v = d :=
  (C.distLeft v).trans ((C.right v).mpr rfl)

/-- For any two vertices, the shorter route through a common end costs at most d. -/
theorem distBound (x y : V) : G.dist x y ≤ d := by
  have hl : G.dist x y ≤ G.dist x u + G.dist u y := C.connected.dist_triangle
  have hr : G.dist x y ≤ G.dist x v + G.dist v y := C.connected.dist_triangle
  rw [dist_comm (u := x) (v := u), C.distLeft, C.distLeft] at hl
  rw [dist_comm (u := v) (v := y), C.distRight, C.distRight] at hr
  have := C.bound x
  have := C.bound y
  omega

theorem diameter : G.diam = d := by
  letI : Nonempty V := ⟨u⟩
  obtain ⟨x, y, h⟩ := exists_dist_eq_diam (G := G)
  refine le_antisymm (h ▸ C.distBound x y) ?_
  rw [← C.distance]
  exact dist_le_diam (connected_iff_ediam_ne_top.mp C.connected)

theorem bipartite : G.IsBipartite := by
  refine ⟨fun x => ⟨C.rank x % 2, by omega⟩, fun {x y} h => ?_⟩
  change (⟨C.rank x % 2, _⟩ : Fin 2) ≠ ⟨C.rank y % 2, _⟩
  intro heq
  have := C.step _ _ h
  have hv : C.rank x % 2 = C.rank y % 2 := congrArg Fin.val heq
  omega

end PST.Certificate
end

-- PST.Recovery
section
/-!
# Recovery and minimality

A certificate is determined by the graph and the source up to a single
overall factor. The Krylov vectors through degree d are independent, so
every invariant subspace containing the initial state has dimension ≥ d+1.
-/

namespace PST.Certificate
open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {d t : ℕ} (C : Certificate G u v d t)

/-- No layer is empty, including in the degenerate diameter-zero case. -/
theorem occupied (k : ℕ) (hk : k ≤ d) : ∃ x, C.rank x = k := by
  induction k with
  | zero => exact ⟨u, (C.left u).mpr rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    obtain ⟨y, _, hy⟩ := C.upperNeighbor x (by omega)
    exact ⟨y, by omega⟩

variable [DecidableEq V]

theorem no_arrival (R : Type*) [Semiring R] {k : ℕ} {x : V} (hk : k < C.rank x) :
    (G.adjMatrix R ^ k) x u = 0 := by
  rw [adjMatrix_pow_apply_eq_card_walk]
  haveI : IsEmpty {p : G.Walk x u | p.length = k} := by
    constructor
    rintro ⟨p, hp⟩
    have h := C.walkBound p
    rw [(C.left u).mpr rfl, zero_add, hp] at h
    exact (not_le_of_gt hk) h
  rw [Fintype.card_eq_zero, Nat.cast_zero]

/-- Count shortest walks directly from the positive weights. -/
theorem arrival {k : ℕ} {x : V} (hk : C.rank x = k) :
    (G.adjMatrix ℕ ^ k) x u * C.w u = t^k * k.factorial * C.w x := by
  induction k generalizing x with
  | zero =>
    have hx := (C.left x).mp hk
    subst x
    simp
  | succ k ih =>
    rw [pow_succ', adjMatrix_mul_apply, sum_mul]
    calc
      _ = ∑ y ∈ G.neighborFinset x, t^k * k.factorial *
          (if C.rank y + 1 = C.rank x then C.w y else 0) := by
        refine sum_congr rfl fun y hy => ?_
        rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
        · rw [if_pos h]
          exact ih (by omega)
        · rw [if_neg (by omega), C.no_arrival ℕ (k := k) (x := y) (by omega)]
          simp
      _ = _ := by
        rw [← mul_sum, C.lower, hk, pow_succ, Nat.factorial_succ]
        ring

/-- Count shortest paths from the source, including the endpoint factor
that clears the rational denominators. -/
theorem recovery (x : V) :
    Fintype.card {p : G.Walk u x | p.length = G.dist u x} * C.w u =
      t ^ (G.dist u x) * (G.dist u x).factorial * C.w x := by
  have h := C.arrival (C.distLeft x).symm
  have sym : (G.adjMatrix ℕ ^ G.dist u x) x u =
      (G.adjMatrix ℕ ^ G.dist u x) u x := by
    change (G.adjMatrix ℕ ^ G.dist u x)ᵀ u x = _
    rw [Matrix.transpose_pow, transpose_adjMatrix]
  rw [sym, adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] at h
  exact h

variable (R : Type*) [Field R] [CharZero R]

/-- The diagonal term in the triangular independence argument is nonzero
over an arbitrary field of characteristic zero. -/
theorem arrival_ne {k : ℕ} {x : V} (hk : C.rank x = k) :
    (G.adjMatrix R ^ k) x u ≠ 0 := by
  have h := C.arrival hk
  have hp : 0 < t^k * k.factorial * C.w x :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos C.tpos) (Nat.factorial_pos _)) (C.pos x)
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_id] at h
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_ne_zero]
  intro he
  rw [he, zero_mul] at h
  exact hp.ne h

include C

/-- The first d+1 Krylov vectors are linearly independent. -/
theorem krylov :
    LinearIndependent R (fun k : Fin (d+1) => fun x => (G.adjMatrix R ^ k.val) x u) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  by_contra h
  let S := univ.filter (fun j => g j ≠ 0)
  have hs : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let m := S.max' hs
  have hm : g m ≠ 0 := (mem_filter.mp (S.max'_mem hs)).2
  obtain ⟨x, hx⟩ := C.occupied m.val (by omega)
  have hy := congrFun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
  rw [sum_eq_single_of_mem m (mem_univ _)] at hy
  · exact (mul_ne_zero hm (C.arrival_ne R hx)) hy
  · intro j hj hne
    by_cases he : g j = 0
    · rw [he, zero_mul]
    · have hjm : j ≤ m := le_max' S _ (mem_filter.mpr ⟨hj, he⟩)
      rw [C.no_arrival R (k := j.val) (x := x) (by omega), mul_zero]


/-- Every invariant reduction containing the initial state must have at
least d+1 dimensions. No assumption about its partition is needed. -/
theorem minimal (S : Submodule R (V → R)) (hu : Pi.single u (1:R) ∈ S)
    (inv : ∀ z ∈ S, G.adjMatrix R *ᵥ z ∈ S) : d+1 ≤ Module.finrank R S := by
  let orbit := fun k : ℕ => fun x => (G.adjMatrix R ^ k) x u
  have mem (k : ℕ) : orbit k ∈ S := by
    induction k with
    | zero =>
      have h : orbit 0 = Pi.single u 1 := by
        ext x
        simp only [orbit, pow_zero, Matrix.one_apply, Pi.single_apply]
      exact h.symm ▸ hu
    | succ k ih =>
      have step : orbit (k+1) = G.adjMatrix R *ᵥ orbit k := by
        ext x
        simp only [orbit, pow_succ', adjMatrix_mul_apply, adjMatrix_mulVec_apply]
      rw [step]
      exact inv _ ih
  let seq : Fin (d+1) → V → R := fun k => orbit k.val
  have lle : Submodule.span R (Set.range seq) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact mem _
  have hli : LinearIndependent R seq := C.krylov R
  simpa only [finrank_span_eq_card hli, Fintype.card_fin] using Submodule.finrank_mono lle


/-- Zero extension at the right boundary of the path. -/
def extendPath (f : Fin (d+1) → R) (k : ℕ) : R :=
  if h : k ≤ d then f ⟨k, Nat.lt_succ_of_le h⟩ else 0

/-- Unnormalized Krawtchouk recurrence acting on coordinates. -/
def pathAction (t : ℕ) (f : Fin (d+1) → R) (k : Fin (d+1)) : R :=
  ((t * k.val : ℕ) : R) * extendPath R f (k.val - 1) +
  ((t * (d - k.val) : ℕ) : R) * extendPath R f (k.val + 1)

/-- The positive column on each layer gives a linear inclusion of the
weighted path coordinates into graph coordinates. -/
def liftPath : (Fin (d+1) → R) →ₗ[R] V → R where
  toFun f x := (C.w x : R) * f ⟨C.rank x, Nat.lt_succ_of_le (C.bound x)⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' a f := by ext x; simp [mul_left_comm]

omit [DecidableEq V] [CharZero R] in
theorem lift_apply (f : Fin (d+1) → R) (x : V) :
    C.liftPath R f x = (C.w x : R) * extendPath R f (C.rank x) := by
  simp [extendPath, C.bound, liftPath]

omit [DecidableEq V] [CharZero R] in
/-- Equation (2.4), seen as an intertwining identity. -/
theorem intertwine (f : Fin (d+1) → R) :
    G.adjMatrix R *ᵥ (C.liftPath R f) = C.liftPath R (pathAction R t f) := by
  ext x
  rw [adjMatrix_mulVec_apply]
  let l := extendPath R f (C.rank x - 1)
  let r := extendPath R f (C.rank x + 1)
  calc
    _ = ((t * C.rank x * C.w x : ℕ) : R) * l +
        ((t * (d - C.rank x) * C.w x : ℕ) : R) * r := by
      rw [← C.lower x, ← C.upper x, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [C.lift_apply]
      rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
      · rw [if_pos h, if_neg (show C.rank x + 1 ≠ C.rank y by omega), Nat.cast_zero,
          zero_mul, add_zero]
        unfold l
        rw [show C.rank x - 1 = C.rank y by omega]
      · rw [if_pos h, if_neg (show C.rank y + 1 ≠ C.rank x by omega), Nat.cast_zero,
          zero_mul, zero_add]
        unfold r
        rw [h]
    _ = _ := by
      simp only [liftPath, pathAction, l, r, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_mul]
      ring

/-- The lower bound is attained by the path reduction. -/
theorem minimal_attained : Module.finrank R (LinearMap.range (C.liftPath R)) = d+1 := by
  apply le_antisymm
  · simpa using LinearMap.finrank_range_le (C.liftPath R)
  apply C.minimal
  · refine ⟨Pi.single 0 ((C.w u : R)⁻¹), ?_⟩
    funext x
    by_cases hx : x = u
    · subst x
      have hw : (C.w u : R) ≠ 0 := Nat.cast_ne_zero.mpr (C.pos u).ne'
      simp [liftPath, (C.left u).mpr rfl, Pi.single_apply, hw]
    · have hr := mt (C.left x).mp hx
      simp [liftPath, Fin.ext_iff, hr, hx]
  · rintro _ ⟨f, rfl⟩
    exact ⟨pathAction R t f, (C.intertwine R f).symm⟩

end PST.Certificate
end

-- PST.Krawtchouk
section
/-!
# The symmetric weighted quotient of the simple graph

Start with the integer weights on each layer. Their Gram matrix is diagonal
and the symmetry of the original graph enforces detailed balance. Rescaling
the columns gives the symmetric Krawtchouk path.
-/

namespace PST

noncomputable section

open SimpleGraph Matrix Finset Real

/-- The integer recurrence matrix. -/
def directedPath (d t : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => if j.val+1 = i.val then (t * i.val : ℕ)
    else if i.val+1 = j.val then (t * (d-i.val) : ℕ) else 0

/-- The symmetrized quotient. -/
def krawtchouk (d t : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => √(directedPath d t i j * directedPath d t j i)

variable {d t : ℕ}

theorem krawtchouk_symm : (krawtchouk d t).IsSymm := by
  ext i j
  simp [krawtchouk, mul_comm]

theorem krawtchouk_off {i j : Fin (d+1)} (h : i.val+1 ≠ j.val) (h' : j.val+1 ≠ i.val) :
    krawtchouk d t i j = 0 := by
  simp [krawtchouk, directedPath, h, h']

theorem krawtchouk_edge {i j : Fin (d+1)} (h : i.val+1 = j.val) :
    krawtchouk d t i j = t * √((j.val * (d+1-j.val) : ℕ) : ℝ) := by
  have h' : j.val+1 ≠ i.val := by omega
  have sub : d+1-j.val = d-i.val := by omega
  simp only [krawtchouk, directedPath, Matrix.of_apply, if_pos h, if_neg h', sub]
  rw [← Real.sqrt_sq (x := (t : ℝ)) (by positivity)] -- only on the RHS
  simp only [Nat.cast_mul]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

namespace Certificate

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (C : Certificate G u v d t)

/-- One integer column per rank. -/
def raw : Matrix V (Fin (d+1)) ℝ :=
  Matrix.of fun x i => if C.rank x = i.val then (C.w x : ℝ) else 0

/-- Squared norm of the i-th column. -/
def mass (i : Fin (d+1)) : ℝ := ∑ x, C.raw x i ^ 2

theorem mass_pos (i : Fin (d+1)) : 0 < C.mass i := by
  obtain ⟨x,hx⟩ := C.occupied i.val (by omega)
  refine Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, mem_univ _, ?_⟩
  simp only [raw, Matrix.of_apply, if_pos hx]
  exact sq_pos_of_pos (Nat.cast_pos.mpr (C.pos x))

theorem gram : C.rawᵀ * C.raw = Matrix.diagonal C.mass := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst j
    simp [mass, sq]
  · apply Finset.sum_eq_zero
    intro x _
    simp only [Matrix.transpose_apply, raw, Matrix.of_apply]
    split_ifs <;> first | omega | simp

theorem raw_eq (j : Fin (d+1)) :
    (fun x => C.raw x j) = C.liftPath ℝ (Pi.single j 1) := by
  funext x
  simp [raw, liftPath, Pi.single_apply, Fin.ext_iff, mul_ite]

private theorem step_single (i j : Fin (d+1)) :
    pathAction ℝ t (Pi.single j 1) i = directedPath d t i j := by
  simp only [pathAction, extendPath, directedPath, Matrix.of_apply]
  split_ifs <;> simp only [Pi.single_apply, Fin.ext_iff, mul_zero, zero_add, add_zero] <;>
    (try split_ifs) <;> simp only [mul_one, mul_zero, zero_add, add_zero, Nat.cast_mul] <;>
    first | omega | rfl | simp [show i.val = 0 by omega]

theorem raw_action : G.adjMatrix ℝ * C.raw = C.raw * directedPath d t := by
  ext x j
  have h := congrFun (C.intertwine ℝ (Pi.single j 1)) x
  rw [← C.raw_eq j, adjMatrix_mulVec_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change G.adjMatrix ℝ x ⬝ᵥ (fun y => C.raw y j) = _
  rw [adjMatrix_dotProduct, h]
  let i : Fin (d+1) := ⟨C.rank x, Nat.lt_succ_of_le (C.bound x)⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · change (C.w x : ℝ) * pathAction ℝ t (Pi.single j 1) i = _
    rw [step_single]
    simp [raw, i]
  · intro k _ hk
    have hne : C.rank x ≠ k.val := fun he => hk (Fin.ext he.symm)
    simp [raw, hne]


/-- The weights of successive levels obey a detailed-balance identity. -/
theorem balance (i j : Fin (d+1)) :
    C.mass i * directedPath d t i j = directedPath d t j i * C.mass j := by
  have h : C.rawᵀ * C.raw * directedPath d t = (directedPath d t)ᵀ * (C.rawᵀ * C.raw) := by
    calc
      _ = C.rawᵀ * (G.adjMatrix ℝ * C.raw) := by rw [C.raw_action, Matrix.mul_assoc]
      _ = (G.adjMatrix ℝ * C.raw)ᵀ * C.raw := by
        rw [Matrix.transpose_mul, transpose_adjMatrix, Matrix.mul_assoc]
      _ = _ := by rw [C.raw_action, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [C.gram] at h
  have hij := congrArg (fun A : Matrix _ _ ℝ => A i j) h
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] using hij

/-- Normalize the disjoint layer columns individually. -/
def norms : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.diagonal (fun i => (√(C.mass i))⁻¹)

def columns : Matrix V (Fin (d+1)) ℝ := C.raw * C.norms

theorem isometry : C.columnsᵀ * C.columns = 1 := by
  unfold columns
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C.rawᵀ, C.gram]
  unfold norms
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · have hp := C.mass_pos i
    have hs := Real.sqrt_pos.mpr hp
    have hs' := Real.sq_sqrt hp.le
    field_simp
    nlinarith
  · rfl

theorem normalization : directedPath d t * C.norms = C.norms * krawtchouk d t := by
  ext i j
  unfold norms
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, krawtchouk, Matrix.of_apply]
  have hp := C.mass_pos i
  have hq := C.mass_pos j
  have hs := Real.sqrt_pos.mpr hp
  have ht := Real.sqrt_pos.mpr hq
  have pos (a b : Fin (d+1)) : 0 ≤ directedPath d t a b := by
    unfold directedPath
    simp only [Matrix.of_apply]
    split_ifs <;> positivity
  have hp₁ := pos i j
  have hp₂ := pos j i
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le,
    Real.sq_sqrt (mul_nonneg hp₁ hp₂)]
  field_simp
  nlinarith only [congrArg (fun z => directedPath d t i j * z) (C.balance i j)]

/-- The *symmetric* path is the actual quotient, not just a matrix similar
to the compression. -/
theorem quotient : G.adjMatrix ℝ * C.columns = C.columns * krawtchouk d t := by
  unfold columns
  rw [← Matrix.mul_assoc, C.raw_action, Matrix.mul_assoc, C.normalization, Matrix.mul_assoc]

theorem compression : C.columnsᵀ * (G.adjMatrix ℝ * C.columns) = krawtchouk d t := by
  rw [C.quotient, ← Matrix.mul_assoc, C.isometry, Matrix.one_mul]


theorem columns_apply (x : V) (j : Fin (d+1)) :
    C.columns x j = if C.rank x = j.val then (C.w x : ℝ) / √(C.mass j) else 0 := by
  rw [columns, norms, Matrix.mul_diagonal]
  simp [raw, ite_mul, div_eq_mul_inv]

theorem columns_support (x : V) (j : Fin (d+1)) :
    0 < C.columns x j ↔ C.rank x = j.val := by
  rw [C.columns_apply]
  split_ifs with h
  · exact iff_of_true (div_pos (Nat.cast_pos.mpr (C.pos x)) (Real.sqrt_pos.mpr (C.mass_pos j))) h
  · simp [h]

/-- Each singleton layer yields the corresponding coordinate vector. -/
theorem singleton_column [DecidableEq V] (j : Fin (d+1)) (a : V)
    (h : ∀ x, C.rank x = j.val ↔ x = a) :
    (fun x => C.columns x j) = Pi.single a 1 := by
  have hm : C.mass j = (C.w a : ℝ)^2 := by
    unfold mass
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [raw, h]
    · intro x _ hx
      simp [raw, h, hx]
  funext x
  rw [C.columns_apply, hm, Real.sqrt_sq (by positivity), Pi.single_apply]
  simp only [h]
  split_ifs with hxa
  · subst x
    exact div_self (Nat.cast_ne_zero.mpr (C.pos a).ne')
  · rfl

theorem initial_column [DecidableEq V] :
    (fun x => C.columns x 0) = Pi.single u 1 :=
  C.singleton_column 0 u C.left

theorem final_column [DecidableEq V] :
    (fun x => C.columns x (Fin.last d)) = Pi.single v 1 :=
  C.singleton_column (Fin.last d) v C.right

end Certificate
end
end PST
end

-- PST.Converse
section
/-!
# Equivalence with real pseudo-equitable realizations

The weighted quotient definition only requires real entries.  For this
particular path, multiplying the entry in layer i by √(d choose i) and
then by a common denominator t^d d! gives integral weights.
-/

namespace PST

open Matrix Finset SimpleGraph Real

variable {V : Type*} [Fintype V]

/-- A pseudo-equitable partition with singleton endpoints. No integrality
or condition on the internal edges of the graph is imposed. -/
structure Pseudo (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (d t : ℕ) where
  rank : V → Fin (d+1)
  S : Matrix V (Fin (d+1)) ℝ
  tpos : 0 < t
  left : ∀ x, (rank x).val = 0 ↔ x = u
  right : ∀ x, (rank x).val = d ↔ x = v
  pos : ∀ x, 0 < S x (rank x)
  zero : ∀ x j, rank x ≠ j → S x j = 0
  iso : Sᵀ * S = 1
  act : G.adjMatrix ℝ * S = S * krawtchouk d t

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}

namespace Pseudo
variable (D : Pseudo G u v d t)

theorem on_layer (x : V) (j : Fin (d+1)) :
    (∑ y ∈ G.neighborFinset x, D.S y j) =
      D.S x (D.rank x) * krawtchouk d t (D.rank x) j := by
  have h := congrArg (fun A : Matrix V (Fin (d+1)) ℝ => A x j) D.act
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  change G.adjMatrix ℝ x ⬝ᵥ (fun y => D.S y j) = _ at h
  rw [adjMatrix_dotProduct, sum_eq_single_of_mem (D.rank x) (mem_univ _)] at h
  · exact h
  · intro y _ hy
    rw [D.zero _ _ (Ne.symm hy), zero_mul]

theorem step (x y : V) (ha : G.Adj x y) :
    (D.rank y).val+1 = (D.rank x).val ∨ (D.rank x).val+1 = (D.rank y).val := by
  by_contra! bad
  have hp : 0 < ∑ z ∈ G.neighborFinset x, D.S z (D.rank y) := by
    apply sum_pos' _ ⟨y, (G.mem_neighborFinset x y).mpr ha, D.pos y⟩
    intro z _
    by_cases he : D.rank z = D.rank y
    · rw [← he]
      exact (D.pos z).le
    · rw [D.zero _ _ he]
  rw [D.on_layer, krawtchouk_off bad.2 bad.1, mul_zero] at hp
  exact (lt_irrefl _ hp)

theorem singleton (a : V) (h : ∀ x, D.rank x = D.rank a → x = a) :
    D.S a (D.rank a) = 1 := by
  have e := congrArg (fun A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ =>
      A (D.rank a) (D.rank a)) D.iso
  rw [Matrix.mul_apply, Matrix.one_apply_eq, sum_eq_single_of_mem a (mem_univ _)] at e
  · rw [Matrix.transpose_apply] at e
    nlinarith only [e, D.pos a]
  · intro x _ hx
    have hn : D.rank x ≠ D.rank a := fun h' => hx (h x h')
    rw [Matrix.transpose_apply, D.zero _ _ hn, zero_mul]

noncomputable def w (x : V) : ℝ := D.S x (D.rank x) * √(d.choose (D.rank x).val : ℝ)

theorem w_pos (x : V) : 0 < D.w x := by
  exact mul_pos (D.pos x)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))

theorem w_left : D.w u = 1 := by
  have hx := (D.left u).mpr rfl
  have hs := D.singleton u fun x h => (D.left x).mp ((congrArg Fin.val h).trans hx)
  simp [w, hs, hx]

theorem w_right : D.w v = 1 := by
  have hx := (D.right v).mpr rfl
  have hs := D.singleton v fun x h => (D.right x).mp ((congrArg Fin.val h).trans hx)
  simp [w, hs, hx]

private theorem convert_lower {i j : Fin (d+1)} (h : j.val+1 = i.val) :
    krawtchouk d t i j * √(d.choose j.val : ℝ) =
      (t * i.val : ℕ) * √(d.choose i.val : ℝ) := by
  have e : krawtchouk d t i j = krawtchouk d t j i := by simp [krawtchouk, mul_comm]
  have hc : d.choose i.val * i.val = d.choose j.val * (d + 1 - i.val) := by
    rw [← h, Nat.add_sub_add_right]
    exact Nat.choose_succ_right_eq d j.val
  rw [e, krawtchouk_edge h]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((d.choose j.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((d.choose i.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((i.val * (d+1-i.val) : ℕ) : ℝ))]
  norm_cast
  linarith only [congrArg (fun z => t^2*i.val*z) hc]

private theorem convert_upper {i j : Fin (d+1)} (h : i.val+1 = j.val) :
    krawtchouk d t i j * √(d.choose j.val : ℝ) =
      (t * (d-i.val) : ℕ) * √(d.choose i.val : ℝ) := by
  have hc : d.choose j.val * j.val = d.choose i.val * (d - i.val) := by
    rw [← h]
    exact Nat.choose_succ_right_eq d i.val
  rw [krawtchouk_edge h, show d+1-j.val = d-i.val by omega]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((d.choose j.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((d.choose i.val : ℕ) : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ ((j.val * (d-i.val) : ℕ) : ℝ))]
  norm_cast
  linarith only [congrArg (fun z => t^2*(d-i.val)*z) hc]


private theorem rescale (x : V) (j : Fin (d+1))
    (p : V → Prop) [DecidablePred p] (hp : ∀ y, p y ↔ D.rank y = j) (a : ℕ)
    (hc : krawtchouk d t (D.rank x) j * √(d.choose j.val : ℝ) =
      a * √(d.choose (D.rank x).val : ℝ)) :
    (∑ y ∈ G.neighborFinset x, if p y then D.w y else 0) = a * D.w x := by
  calc
    _ = (∑ y ∈ G.neighborFinset x, D.S y j) * √(d.choose j.val : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : p y
      · rw [if_pos h, w, (hp y).mp h]
      · rw [if_neg h, D.zero y j (mt (hp y).mpr h), zero_mul]
    _ = _ := by rw [D.on_layer, mul_assoc, hc, w]; ring

theorem lower (x : V) :
    (∑ y ∈ G.neighborFinset x,
      if (D.rank y).val + 1 = (D.rank x).val then D.w y else 0) =
        (t * (D.rank x).val : ℕ) * D.w x := by
  by_cases hx : (D.rank x).val = 0
  · simp [hx]
  let j : Fin (d+1) := ⟨(D.rank x).val - 1, by omega⟩
  refine D.rescale x j _ ?_ _ ?_
  · intro y; rw [Fin.ext_iff]; dsimp [j]; omega
  · exact convert_lower (by dsimp [j]; omega)

theorem upper (x : V) :
    (∑ y ∈ G.neighborFinset x,
      if (D.rank x).val + 1 = (D.rank y).val then D.w y else 0) =
        (t * (d-(D.rank x).val) : ℕ) * D.w x := by
  by_cases hx : (D.rank x).val = d
  · have hno (y : V) : d+1 ≠ (D.rank y).val := by omega
    simp [hx, hno]
  let j : Fin (d+1) := ⟨(D.rank x).val + 1, by omega⟩
  refine D.rescale x j _ ?_ _ ?_
  · intro y; rw [Fin.ext_iff]; dsimp [j]; omega
  · exact convert_upper rfl

private theorem integral_at {x : V} {i : ℕ} (hx : (D.rank x).val = i) :
    ∃ m : ℕ, (m : ℝ) = ((t^i * i.factorial : ℕ) : ℝ) * D.w x := by
  induction i generalizing x with
  | zero =>
    obtain rfl := (D.left x).mp hx
    exact ⟨1, by simp [D.w_left]⟩
  | succ i ih =>
    have h (y : V) : ∃ m : ℕ, (m : ℝ) = ((t^i * i.factorial : ℕ) : ℝ) *
        (if (D.rank y).val + 1 = (D.rank x).val then D.w y else 0) := by
      split_ifs with he
      · exact ih (by omega)
      · exact ⟨0, by simp⟩
    choose m hm using h
    refine ⟨∑ y ∈ G.neighborFinset x, m y, ?_⟩
    rw [Nat.cast_sum]
    simp only [hm, ← Finset.mul_sum]
    rw [D.lower, hx, pow_succ, Nat.factorial_succ]
    push_cast
    ring

def common (d t : ℕ) := t^d * d.factorial

theorem integral (x : V) : ∃ m : ℕ, (m : ℝ) = (common d t : ℝ) * D.w x := by
  have h : (D.rank x).val ≤ d := by omega
  obtain ⟨m, hm⟩ := D.integral_at (x := x) rfl
  have hd : t^(D.rank x).val * (D.rank x).val.factorial ∣ common d t :=
    mul_dvd_mul (pow_dvd_pow _ h) (Nat.factorial_dvd_factorial h)
  obtain ⟨a, ha⟩ := hd
  refine ⟨a*m, ?_⟩
  rw [ha, Nat.cast_mul, hm, Nat.cast_mul _ a]
  ring

noncomputable def weights (x : V) := (D.integral x).choose

theorem weights_eq (x : V) :
    (D.weights x : ℝ) = (common d t : ℝ) * D.w x := (D.integral x).choose_spec

noncomputable def cert : Certificate G u v d t where
  rank x := (D.rank x).val
  w := D.weights
  tpos := D.tpos
  pos x := by
    have hp : 0 < common d t := Nat.mul_pos (Nat.pow_pos D.tpos) (Nat.factorial_pos _)
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [D.weights_eq]
    exact mul_pos (Nat.cast_pos.mpr hp) (D.w_pos x)
  bound x := by omega
  left := D.left
  right := D.right
  ends := by
    apply (Nat.cast_injective (R := ℝ))
    rw [D.weights_eq, D.weights_eq, D.w_left, D.w_right]
  step := D.step
  lower x := by
    apply (Nat.cast_injective (R := ℝ))
    rw [Nat.cast_sum, Nat.cast_mul]
    simp only [apply_ite Nat.cast, Nat.cast_zero, D.weights_eq, ← mul_ite_zero, ← Finset.mul_sum]
    rw [D.lower]
    ring
  upper x := by
    apply (Nat.cast_injective (R := ℝ))
    rw [Nat.cast_sum, Nat.cast_mul]
    simp only [apply_ite Nat.cast, Nat.cast_zero, D.weights_eq, ← mul_ite_zero, ← Finset.mul_sum]
    rw [D.upper]
    ring

end Pseudo


noncomputable def Certificate.pseudo (C : Certificate G u v d t) :
    Pseudo G u v d t where
  rank x := ⟨C.rank x, Nat.lt_succ_of_le (C.bound x)⟩
  S := C.columns
  tpos := C.tpos
  left := C.left
  right := C.right
  pos x := (C.columns_support x _).mpr rfl
  zero x j h := by
    rw [C.columns_apply, if_neg]
    exact fun he => h (Fin.ext he)
  iso := C.isometry
  act := C.quotient

/-- The real partition formulation and the integer certificate are
equivalent, on the same graph with the very same endpoints and scale. -/
theorem pseudo_iff :
    Nonempty (Pseudo G u v d t) ↔ Nonempty (Certificate G u v d t) :=
  ⟨fun ⟨D⟩ => ⟨D.cert⟩, fun ⟨C⟩ => ⟨C.pseudo⟩⟩

end PST
end

-- PST.Ordinary
section
/-!
# The square-class obstruction to ordinary equitable partitions

For any positive integer scale t, an ordinary equitable path quotient tJ_d
with a singleton first cell has order at least 2^(d - 8⌊√d⌋). We prove a
sharper finite inequality with the lcm in place of the error exponent.
-/
namespace PST.Ordinary
open Finset

/-- LCM of 1 through m. In particular, H 0 = 1. -/
def H (m : ℕ) := (Icc 1 m).lcm id

theorem H_pos (m : ℕ) : 0 < H m := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro k hk
  change k ≠ 0
  have := (mem_Icc.mp hk).1
  omega

theorem dvd_H {m a : ℕ} (ha : 0 < a) (ham : a ≤ m) : a ∣ H m :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨ha, ham⟩)

theorem H_mono {m n : ℕ} (h : m ≤ n) : H m ≤ H n := by
  apply Nat.le_of_dvd (H_pos n)
  apply Finset.lcm_dvd
  intro k hk
  exact dvd_H (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans h)

/-- If p^k lies just above m and at most 2m, it contributes one carry
to the addition m + m in base p. -/
theorem divides_middle {p k m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hl : m < p^k) (hr : p^k ≤ 2*m) : p ∣ (2*m).choose m := by
  have hbin : (2*m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hlog := (Nat.le_log_iff_pow_le hp.one_lt (show 2*m ≠ 0 by omega)).mpr hr
  have hk : 0 < k := by by_contra! h; simp [show k = 0 by omega] at hl; omega
  have hcarry : 1 ≤ ((2*m).choose m).factorization p := by
    rw [Nat.factorization_choose hp (show m ≤ 2*m by omega) (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨hk, by omega⟩, ?_⟩⟩
    rw [show 2*m-m = m by omega, Nat.mod_eq_of_lt hl]
    omega
  simpa using (hp.pow_dvd_iff_le_factorization hbin).mpr hcarry

theorem H_double_dvd {m : ℕ} (hm : 0 < m) :
    H (2*m) ∣ H m * (2*m).choose m := by
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).mpr
  intro p k hp hpka
  have hr : p^k ≤ 2*m := (Nat.le_of_dvd ha₁ hpka).trans ha₂
  by_cases h : p^k ≤ m
  · exact dvd_mul_of_dvd_left (dvd_H (pow_pos hp.pos _) h) _
  · have hpdiv := divides_middle hp hm (by omega) hr
    cases k with
    | zero => simp at h; omega
    | succ k =>
      rw [pow_succ] at hr ⊢
      have h₁ := Nat.mul_le_mul_left (p^k) hp.two_le
      exact mul_dvd_mul (dvd_H (pow_pos hp.pos _) (by omega)) hpdiv

theorem H_pow_two (k : ℕ) : H (2^k) ≤ 4^(2^k) := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm (2^k), two_mul, pow_add]
    have h := Nat.le_of_dvd
      (Nat.mul_pos (H_pos (2^k)) (Nat.choose_pos (by omega : 2^k ≤ 2*(2^k))))
      (H_double_dvd (Nat.pow_pos (by decide)))
    rw [two_mul] at h
    refine h.trans (Nat.mul_le_mul ih ?_)
    have hb := Nat.choose_le_two_pow (2^k + 2^k) (2^k)
    rwa [pow_add, ← mul_pow, show 2*2 = 4 by decide] at hb

theorem H_bound (m : ℕ) : H m ≤ 4^(2*m) := by
  by_cases hm : m = 0
  · simp [hm, H]
  let k := Nat.log 2 m
  have hu : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  have hl : 2^k ≤ m := Nat.pow_log_le_self _ hm
  refine (H_mono hu.le).trans ((H_pow_two (k+1)).trans ?_)
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega)

/-- Positive integral forward/backward degrees at each interface force
the size of every cell into the square class of its binomial coefficient. -/
theorem square_class {d t : ℕ} {n b c : ℕ → ℕ}
    (ht : 0 < t) (h₀ : n 0 = 1)
    (bal : ∀ k < d, n k * b k = n (k+1) * c k)
    (quot : ∀ k < d, b k * c k = t^2 * (k+1) * (d-k))
    {k : ℕ} (hk : k ≤ d) :
    ∃ a z : ℕ, 0 < a ∧ 0 < z ∧ n k * a^2 = d.choose k * z^2 := by
  induction k with
  | zero => exact ⟨1, 1, Nat.one_pos, Nat.one_pos, by simp [h₀]⟩
  | succ k ih =>
    obtain ⟨a,z,ha,hz,he⟩ := ih (by omega)
    have hq := quot k hk
    have hc : 0 < c k := by
      have hprod : 0 < b k * c k := by
        rw [hq]
        exact Nat.mul_pos (Nat.mul_pos (pow_pos ht _) (by omega)) (by omega)
      by_contra! h
      rw [show c k = 0 by omega, mul_zero] at hprod
      omega
    refine ⟨a*c k,z*t*(k+1),Nat.mul_pos ha hc,Nat.mul_pos (Nat.mul_pos hz ht) (by omega),?_⟩
    calc
      _ = n (k+1) * c k * (a^2 * c k) := by ring
      _ = n k * a^2 * (b k * c k) := by rw [← bal k hk]; ring
      _ = d.choose k * (d-k) * (z^2 * t^2 * (k+1)) := by rw [he, hq]; ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

/-- Divisibility, not merely an inequality: the saving in any binomial
coefficient is controlled by the *same* H(√d)², independent of the rank. -/
theorem binomial_dvd {d k n a z : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (ha : 0 < a) (hz : 0 < z) (he : n * a^2 = d.choose k * z^2) :
    d.choose k ∣ n * (H d.sqrt)^2 := by
  have hb := Nat.choose_pos hk
  have hn : 0 < n := by
    have h : 0 < n*a^2 := he.symm ▸ Nat.mul_pos hb (pow_pos hz _)
    exact Nat.pos_of_mul_pos_right h
  refine (Nat.factorization_le_iff_dvd hb.ne'
    (Nat.mul_pos hn (pow_pos (H_pos _) _)).ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · let q := (d.choose k).factorization p / 2
    have hq : p^q ≤ d.sqrt := by
      rw [Nat.le_sqrt', ← pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right hp.pos (by unfold q; omega))
        (Nat.pow_factorization_choose_le (k := k) (p := p) hd)
    have hH := (hp.pow_dvd_iff_le_factorization (H_pos d.sqrt).ne').mp
      (dvd_H (pow_pos hp.pos _) hq)
    have hv := congrArg (fun r : ℕ => r.factorization p) he
    simp only [Nat.factorization_mul hn.ne' (pow_pos ha 2).ne',
      Nat.factorization_mul hb.ne' (pow_pos hz 2).ne',
      Nat.factorization_mul hn.ne' (pow_pos (H_pos _) 2).ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv ⊢
    unfold q at hH
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem total_bound {d t : ℕ} {n b c : ℕ → ℕ}
    (hd : 0 < d) (ht : 0 < t) (h₀ : n 0 = 1)
    (bal : ∀ k < d, n k * b k = n (k+1) * c k)
    (quot : ∀ k < d, b k * c k = t^2 * (k+1) * (d-k)) :
    2^d ≤ (∑ k ∈ range (d+1), n k) * (H d.sqrt)^2 := by
  rw [← Nat.sum_range_choose, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨a,z,ha,hz,he⟩ := square_class ht h₀ bal quot hkd
  have hn : 0 < n k := by
    have h : 0 < n k*a^2 := he.symm ▸ Nat.mul_pos (Nat.choose_pos hkd) (pow_pos hz _)
    exact Nat.pos_of_mul_pos_right h
  exact Nat.le_of_dvd (Nat.mul_pos hn (pow_pos (H_pos _) _)) (binomial_dvd hd hkd ha hz he)

/-- A completely explicit form of the exponential lower bound. -/
theorem exponential {d t : ℕ} {n b c : ℕ → ℕ}
    (hd : 0 < d) (ht : 0 < t) (h₀ : n 0 = 1)
    (bal : ∀ k < d, n k * b k = n (k+1) * c k)
    (quot : ∀ k < d, b k * c k = t^2 * (k+1) * (d-k)) :
    2^(d - 8*d.sqrt) ≤ ∑ k ∈ range (d+1), n k := by
  have h := total_bound hd ht h₀ bal quot
  have hH : H d.sqrt ^ 2 ≤ 2^(8*d.sqrt) := by
    have h₁ := Nat.pow_le_pow_left (H_bound d.sqrt) 2
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul,
      show 2*(2*d.sqrt*2) = 8*d.sqrt by ring] at h₁
    exact h₁
  have h' := h.trans (Nat.mul_le_mul_left _ hH)
  by_cases hbig : 8*d.sqrt ≤ d
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) (n := 8*d.sqrt))
    rw [← Nat.pow_add, Nat.sub_add_cancel hbig]
    exact h'
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    have h₁ := Finset.single_le_sum (f := n) (fun x _ => Nat.zero_le _)
      (show 0 ∈ range (d+1) by simp)
    rwa [h₀] at h₁

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cell (rank : V → ℕ) (k : ℕ) := univ.filter (fun v => rank v = k)

/-- These are the necessary local data for an ordinary equitable quotient.
We even allow extra edges within a cell or between nonconsecutive cells:
the obstruction only needs the displayed conditions. -/
structure Data (d t : ℕ) where
  rank : V → ℕ
  forward : ℕ → ℕ
  backward : ℕ → ℕ
  bound : ∀ v, rank v ≤ d
  singleton : (cell rank 0).card = 1
  out_deg : ∀ k < d, ∀ x ∈ cell rank k,
    ((cell rank (k+1)).filter (G.Adj x)).card = forward k
  in_deg : ∀ k < d, ∀ x ∈ cell rank (k+1),
    ((cell rank k).filter (G.Adj x)).card = backward k
  weights : ∀ k < d, forward k * backward k = t^2 * (k+1) * (d-k)

namespace Data
variable {G} {d t : ℕ} (A : Data G d t)

theorem balance (k : ℕ) (hk : k < d) :
    (cell A.rank k).card * A.forward k =
      (cell A.rank (k+1)).card * A.backward k := by
  have hs (x y : V) : (if G.Adj x y then 1 else (0:ℕ)) =
      (if G.Adj y x then 1 else (0:ℕ)) := by
    by_cases hxy : G.Adj x y
    · rw [if_pos hxy, if_pos hxy.symm]
    · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]
  rw [← Finset.sum_const_nat (A.out_deg k hk), ← Finset.sum_const_nat (A.in_deg k hk)]
  have cnt (x : V) (S : Finset V) : (S.filter (G.Adj x)).card =
      ∑ y ∈ S, if G.Adj x y then 1 else (0 : ℕ) := by simp
  simp only [cnt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hs x y

theorem order :
    (∑ k ∈ range (d+1), (cell A.rank k).card) = Fintype.card V := by
  have hm : ∀ x ∈ univ, A.rank x ∈ range (d+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (A.bound x))
  simpa [cell] using Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))

include A

/-- The order obstruction for any finite simple graph carrying the
ordinary equitable data for t J_d. -/
theorem graph_bound (hd : 0 < d) (ht : 0 < t) :
    2^(d - 8*d.sqrt) ≤ Fintype.card V := by
  rw [← A.order]
  exact exponential (n := fun k => (cell A.rank k).card) hd ht A.singleton A.balance A.weights

theorem graph_bound_lcm (hd : 0 < d) (ht : 0 < t) :
    2^d ≤ Fintype.card V * (H d.sqrt)^2 := by
  rw [← A.order]
  exact total_bound (n := fun k => (cell A.rank k).card) hd ht A.singleton A.balance A.weights

end Data
end
end PST.Ordinary
end

-- PST.Cube
section
/-!
# Realizing the ordinary upper bound

The graph is specified directly from the sizes of its layers by wrapping
successive rows cyclically around the next layer. The same cyclic-allocation
lemmas used in the quadratic construction give a simple biregular block.
-/
namespace PST.Ordinary.Cube
open Finset Budget

def width (d t k : ℕ) := if k = 0 ∨ k = d then 1 else t^2 * d.choose k
def forward (d t k : ℕ) := if k = 0 then t^2*d else if k+1 = d then 1 else t*(d-k)
def backward (d t k : ℕ) := if k = 0 then 1 else if k+1 = d then t^2*d else t*(k+1)
def wt (d t k : ℕ) := if k = 0 ∨ k = d then t else 1

variable {d t k : ℕ}

theorem equations (hd : 2 ≤ d) (hk : k < d) :
    width d t k * forward d t k = backward d t k * width d t (k+1) ∧
    forward d t k * backward d t k = t^2 * (k+1) * (d-k) ∧
    forward d t k * wt d t (k+1) = t*(d-k)*wt d t k ∧
    backward d t k * wt d t k = t*(k+1)*wt d t (k+1) := by
  by_cases hzero : k = 0
  · subst k
    simp [width, forward, backward, wt, show 1 ≠ d by omega, show 0 ≠ d by omega]
    all_goals ring
  by_cases hlast : k+1 = d
  · subst d
    simp [width, forward, backward, wt, hzero, Nat.choose_succ_self_right]
    all_goals ring
  · simp only [width, forward, backward, wt, hzero, hlast, show k ≠ d by omega,
      show k+1 ≠ 0 by omega, or_self, if_false]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hn := congrArg (fun a : ℕ => a*t^3) (Nat.choose_succ_right_eq d k)
      linarith only [hn]
    · ring
    · trivial
    · trivial

theorem width_pos (ht : 0 < t) (hk : k ≤ d) : 0 < width d t k := by
  unfold width
  split
  · decide
  · exact Nat.mul_pos (pow_pos ht _) (Nat.choose_pos hk)

theorem fit (ht : 0 < t) (hd : 2 ≤ d) (hk : k < d) :
    forward d t k ≤ width d t (k+1) := by
  by_cases hzero : k = 0
  · subst k
    simp [forward, width, show 1 ≠ d by omega]
  by_cases hlast : k+1 = d
  · simp [forward, width, hzero, hlast]
  · simp only [forward, width, hzero, hlast, show k+1 ≠ 0 by omega, or_self, if_false]
    have h₁ : d-k ≤ d.choose (k+1) := by
      rw [← Nat.choose_symm (show k+1 ≤ d by omega)]
      have h₂ := Nat.choose_le_choose (d-(k+1)) (show d-(k+1)+1 ≤ d by omega)
      rw [Nat.choose_succ_self_right, show d-(k+1)+1 = d-k by omega] at h₂
      exact h₂
    exact Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_right t ht) h₁

private theorem cyc_rows {a b w c : ℕ} (hw : a*w = b*c) (hc : 0 < c) (r : Fin c) :
    (∑ x : Fin a, cyclic c r.val (x.val * w) w) = b := by
  have tel (m : ℕ) : (∑ x ∈ range m, cyclic c r.val (x*w) w) = cyclic c r.val 0 (m*w) := by
    induction m with
    | zero => simp [cyclic]
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.succ_mul, cyclic_add, zero_add]
  rw [← Finset.sum_range (fun x => cyclic c r.val (x*w) w), tel, hw, cyclic,
    Nat.add_mul_div_right _ _ hc]
  omega

abbrev Vertex (d t : ℕ) := Σ j : Fin (d+1), Fin (width d t j.val)
def rank (x : Vertex d t) := x.1.val

def up (x y : Vertex d t) : Prop :=
  rank x + 1 = rank y ∧
    cyclic (width d t (rank y)) y.2.val (x.2.val * forward d t (rank x)) (forward d t (rank x)) = 1

def graph (d t : ℕ) : SimpleGraph (Vertex d t) where
  Adj x y := up x y ∨ up y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := by
    constructor
    intro x h
    rcases h with h | h <;> have := h.1 <;> omega

instance : DecidableRel (@up d t) := fun _ _ => by unfold up; infer_instance

instance : DecidableRel (graph d t).Adj :=
  fun x y => by change Decidable (up x y ∨ up y x); unfold up; infer_instance

private def vertex {k : ℕ} (hk : k ≤ d) (x : Fin (width d t k)) : Vertex d t :=
  ⟨⟨k, Nat.lt_succ_of_le hk⟩, x⟩

private theorem sum_cell (hk : k ≤ d) (g : Vertex d t → ℕ) :
    (∑ v ∈ cell rank k, g v) = ∑ x : Fin (width d t k), g (vertex hk x) := by
  symm
  refine Finset.sum_bij (fun x _ => vertex hk x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro x hx y hy h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨⟨j,hj⟩,y⟩ hy
    have h := (mem_filter.mp hy).2
    change j = k at h
    subst j
    exact ⟨y, mem_univ _, rfl⟩

theorem card_cell (hk : k ≤ d) :
    (cell (@rank d t) k).card = width d t k := by
  simpa using sum_cell hk (fun _ : Vertex d t => 1)

private theorem adj_num (hd : 2 ≤ d) (ht : 0 < t) (x y : Vertex d t)
    (h : rank x + 1 = rank y) :
    (if (graph d t).Adj x y then 1 else 0 : ℕ) =
      cyclic (width d t (rank y)) y.2.val (x.2.val * forward d t (rank x))
        (forward d t (rank x)) := by
  have hy : rank y ≤ d := Nat.le_of_lt_succ y.1.isLt
  have hcyc := cyclic_le (k := 1) (P := forward d t (rank x)) y.2.val
    (x.2.val * forward d t (rank x)) (width_pos ht hy)
    (by rw [← h, one_mul]; exact fit ht hd (by omega))
  change (if up x y ∨ up y x then _ else _) = _
  simp only [up, h, true_and]
  split <;> omega

theorem out_count (hd : 2 ≤ d) (ht : 0 < t) (hk : k < d) (x : Vertex d t)
    (hx : x ∈ cell rank k) : ((cell rank (k+1)).filter ((graph d t).Adj x)).card =
      forward d t k := by
  have h := (mem_filter.mp hx).2
  have hc := width_pos ht hk
  have hb : (∑ y ∈ cell rank (k+1), if (graph d t).Adj x y then 1 else (0 : ℕ)) =
      ((cell rank (k+1)).filter ((graph d t).Adj x)).card := by simp
  rw [← hb, sum_cell hk]
  calc
    _ = ∑ y : Fin (width d t (k+1)), cyclic (width d t (k+1)) y.val
          (x.2.val * forward d t k) (forward d t k) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [adj_num hd ht _ _ (show rank x + 1 = k + 1 from congrArg Nat.succ h), h]
      rfl
    _ = _ := by
      rw [← Finset.sum_range (fun y =>
        cyclic (width d t (k+1)) y (x.2.val * forward d t k) (forward d t k))]
      exact cyclic_sum _ _ hc

theorem in_count (hd : 2 ≤ d) (ht : 0 < t) (hk : k < d) (x : Vertex d t)
    (hx : x ∈ cell rank (k+1)) : ((cell rank k).filter ((graph d t).Adj x)).card =
      backward d t k := by
  have h := (mem_filter.mp hx).2
  have hc := width_pos ht hk
  have hb : (∑ y ∈ cell rank k, if (graph d t).Adj y x then 1 else (0 : ℕ)) =
      ((cell rank k).filter ((graph d t).Adj x)).card := by
    have he (y : Vertex d t) : (if (graph d t).Adj y x then 1 else (0 : ℕ)) =
        (if (graph d t).Adj x y then 1 else (0 : ℕ)) := by
      by_cases hxy : (graph d t).Adj x y
      · rw [if_pos hxy.symm, if_pos hxy]
      · rw [if_neg (fun he => hxy he.symm), if_neg hxy]
    simp only [he]
    simp
  rw [← hb, sum_cell hk.le]
  let r : Fin (width d t (k+1)) := ⟨x.2.val, by rw [← h]; exact x.2.isLt⟩
  calc
    _ = ∑ y : Fin (width d t k), cyclic (width d t (k+1)) r.val
          (y.val * forward d t k) (forward d t k) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [adj_num hd ht (vertex hk.le y) x h.symm, h]
      rfl
    _ = _ := cyc_rows (equations (t := t) hd hk).1 hc r

def data (hd : 2 ≤ d) (ht : 0 < t) : Data (graph d t) d t where
  rank := rank
  forward := forward d t
  backward := backward d t
  bound x := Nat.le_of_lt_succ x.1.isLt
  singleton := by rw [card_cell (Nat.zero_le d)]; simp [width]
  out_deg _ := out_count hd ht
  in_deg _ := in_count hd ht
  weights _ hk := (equations hd hk).2.1

theorem order (hd : 2 ≤ d) (ht : 0 < t) :
    Fintype.card (Vertex d t) = 2 + t^2 * (2^d - 2) := by
  have h (k : ℕ) :
      width d t k + (if k = 0 then t^2 else 0) + (if k = d then t^2 else 0) =
      t^2 * d.choose k + (if k = 0 then 1 else 0) + (if k = d then 1 else 0) := by
    by_cases h₀ : k = 0
    · subst k; simp [width, show 0 ≠ d by omega, Nat.add_comm]
    by_cases h₁ : k = d
    · subst k; simp [width, show d ≠ 0 by omega, Nat.add_comm]
    simp [width, h₀, h₁]
  have hh := Finset.sum_congr (s₁ := range (d+1)) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.sum_range_choose,
    Finset.sum_ite_eq', mem_range, Nat.zero_lt_succ, Nat.lt_succ_self, if_true] at hh
  have hpow : 2 ≤ 2^d := Nat.le_trans (by decide : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) hd)
  have hsub := Nat.mul_sub_left_distrib (t^2) (2^d) 2
  rw [← (data hd ht).order]
  have hw : (∑ k ∈ range (d+1), (cell (@rank d t) k).card) =
      ∑ k ∈ range (d+1), width d t k := by
    exact Finset.sum_congr rfl fun k hk => card_cell (Nat.le_of_lt_succ (mem_range.mp hk))
  change (∑ k ∈ range (d+1), (cell (@rank d t) k).card) = _
  rw [hw, hsub]
  have hmul := Nat.mul_le_mul_left (t^2) hpow
  omega

private theorem neighbor_count (x : Vertex d t) (g : ℕ → Prop) [DecidablePred g]
    (k : ℕ) (he : ∀ j, g j ↔ j = k) :
    (∑ y ∈ (graph d t).neighborFinset x, if g (rank y) then wt d t (rank y) else 0) =
    ((cell rank k).filter ((graph d t).Adj x)).card * wt d t k := by
  rw [← sum_filter, SimpleGraph.neighborFinset_eq_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr ?_ ?_
  · ext y
    simp [cell, he, and_comm]
  · intro y hy
    rw [(mem_filter.mp (mem_filter.mp hy).1).2]

private theorem rank_mem (x : Vertex d t) : x ∈ cell rank (rank x) :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

private def endpoint (hk : k ≤ d) (h : k = 0 ∨ k = d) (t : ℕ) : Vertex d t :=
  vertex hk ⟨0, by rw [width, if_pos h]; decide⟩

private theorem only (hk : k ≤ d) (h : k = 0 ∨ k = d) (x : Vertex d t) :
    rank x = k ↔ x = endpoint hk h t := by
  constructor
  · intro he
    have hm : x ∈ cell rank k := mem_filter.mpr ⟨mem_univ _, he⟩
    have hh : endpoint hk h t ∈ cell rank k := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hc := card_cell (t := t) hk
    rw [width, if_pos h] at hc
    exact Finset.card_le_one.mp hc.le x hm (endpoint hk h t) hh
  · rintro rfl
    rfl

/-- The same graph and the same ranks satisfy the full transfer certificate.
Its weights are constant on each layer. -/
def certificate (hd : 2 ≤ d) (ht : 0 < t) :
    Certificate (graph d t) (endpoint (Nat.zero_le d) (Or.inl rfl) t)
      (endpoint (Nat.le_refl d) (Or.inr rfl) t) d t where
  rank := rank
  w x := wt d t (rank x)
  tpos := ht
  pos _ := by unfold wt; split <;> omega
  bound x := Nat.le_of_lt_succ x.1.isLt
  left := only _ _
  right := only _ _
  ends := by
    change wt d t 0 = wt d t d
    simp [wt]
  step x y ha := by
    rcases ha with ha | ha
    · exact Or.inr ha.1
    · exact Or.inl ha.1
  lower x := by
    by_cases hx : rank x = 0
    · simp [hx]
    let k := rank x - 1
    have hk : k+1 = rank x := by unfold k; omega
    have hkd : k < d := by
      have := (data hd ht).bound x
      change rank x ≤ d at this
      omega
    have hmem : x ∈ cell rank (k+1) := by rw [hk]; exact rank_mem x
    rw [neighbor_count x (fun j => j+1 = rank x) k (fun j => by omega),
      in_count hd ht hkd x hmem, ← hk]
    exact (equations hd hkd).2.2.2
  upper x := by
    have hxd : rank x ≤ d := Nat.le_of_lt_succ x.1.isLt
    by_cases hx : rank x = d
    · have hy (y : Vertex d t) : d+1 ≠ rank y := by
        have : rank y ≤ d := Nat.le_of_lt_succ y.1.isLt
        omega
      simp [hx, hy]
    have hxd' : rank x < d := by omega
    rw [neighbor_count x (fun j => rank x+1 = j) (rank x+1) (fun _ => eq_comm),
      out_count hd ht hxd' x (rank_mem x)]
    exact (equations hd hxd').2.2.1

/-- Matching construction for the ordinary-equitable obstruction at
every positive integer scale, with both endpoints singletons. -/
theorem ordinary_upper (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v : V) (A : Data G d t) (C : Certificate G u v d t),
      Fintype.card V = 2 + t^2 * (2^d - 2) ∧ C.rank = A.rank ∧
      (∀ x y, A.rank x = A.rank y → C.w x = C.w y) :=
  ⟨Vertex d t, inferInstance, graph d t, inferInstance, _, _, data hd ht,
    certificate hd ht, order hd ht, rfl, fun _ _ e => congrArg (wt d t) e⟩

end PST.Ordinary.Cube
end

-- PST.Dynamics
section
/-!
# Exact transfer from a local certificate

The two neighbour identities give the full trajectory, not just its value at
the transfer time. Differentiate a product of powers of sine and cosine and
identify the derivative with the adjacency action. To justify uniqueness
directly, differentiate the transported state exp((z-s)A) f(s).
-/

open scoped Matrix Matrix.Norms.Operator

noncomputable section
namespace PST

variable {V : Type*} [Fintype V]

/-- Matrix exponential solution formula, proved without diagonalization. -/
theorem solution_eq_exp [DecidableEq V] (A : Matrix V V ℂ) (f : ℂ → V → ℂ)
    (hf : ∀ s x, HasDerivAt (fun z => f z x) ((A *ᵥ f s) x) s) (z : ℂ) :
    NormedSpace.exp (z • A) *ᵥ f 0 = f z := by
  let M := fun s : ℂ => NormedSpace.exp ((z - s) • A)
  have hM (s : ℂ) (i j : V) :
      HasDerivAt (fun b => M b i j) (-(M s * A) i j) s := by
    let L : Matrix V V ℂ →L[ℂ] ℂ :=
      ⟨Matrix.entryLinearMap ℂ ℂ i j, continuous_id.matrix_elem i j⟩
    have h : HasDerivAt M (-(M s * A)) s := by
      have h' := (hasDerivAt_exp_smul_const A (z - s)).scomp s
        ((hasDerivAt_id' s).const_sub z)
      simpa only [neg_smul, one_smul, M, Function.comp_def] using! h'
    exact L.hasFDerivAt.comp_hasDerivAt s h
  funext x
  let g := fun s : ℂ => (M s *ᵥ f s) x
  have hg (s : ℂ) : HasDerivAt g 0 s := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (i : V) _ => (hM s x i).fun_mul (hf s i))
    have hcancel : (∑ i : V, (-(M s * A) x i * f s i + M s x i * (A *ᵥ f s) i)) = 0 := by
      simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
      change -((M s * A) *ᵥ f s) x + (M s *ᵥ (A *ᵥ f s)) x = 0
      rw [Matrix.mulVec_mulVec, neg_add_cancel]
    rw [hcancel] at hh
    exact hh
  have h := is_const_of_deriv_eq_zero (f := g) (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) 0 z
  simpa only [g, M, sub_zero, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using h

namespace Certificate

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}
    (C : Certificate G u v d t)

/-- Rank and complementary rank are kept separate to simplify the boundary cases. -/
def profile (a b : ℕ) (X Y : ℂ) := X ^ a * Y ^ b

/-- Adjacency action on any weighted monomial in rank and complementary rank. -/
theorem adj_profile (x : V) (X Y : ℂ) :
    (G.adjMatrix ℂ *ᵥ (fun y => (C.w y : ℂ) * profile (C.rank y) (d - C.rank y) X Y)) x =
      ((t * C.rank x * C.w x : ℕ) : ℂ) * profile (C.rank x - 1) (d - C.rank x + 1) X Y +
      ((t * (d - C.rank x) * C.w x : ℕ) : ℂ) * profile (C.rank x + 1) (d - C.rank x - 1) X Y := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, ← C.lower x, ← C.upper x, Nat.cast_sum, Nat.cast_sum,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx := C.bound x
  rcases C.step x y ((G.mem_neighborFinset x y).mp hy) with h | h
  · rw [if_pos h, if_neg (show C.rank x + 1 ≠ C.rank y by omega),
        Nat.cast_zero, zero_mul, add_zero, show C.rank x - 1 = C.rank y by omega,
        show d - C.rank x + 1 = d - C.rank y by omega]
  · rw [if_pos h, if_neg (show C.rank y + 1 ≠ C.rank x by omega),
        Nat.cast_zero, zero_mul, zero_add, h, show d - C.rank x - 1 = d - C.rank y by omega]

/-- The candidate solution, scaled by the common endpoint weight. -/
def state (s : ℂ) (x : V) : ℂ :=
  (C.w x : ℂ) * profile (C.rank x) (d - C.rank x)
    (-Complex.I * Complex.sin (t * s)) (Complex.cos (t * s))

private theorem trig_pair (t : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => -Complex.I * Complex.sin (t * z))
      ((-Complex.I) * t * Complex.cos (t * s)) s ∧
    HasDerivAt (fun z : ℂ => Complex.cos (t * z))
      ((-Complex.I) * t * (-Complex.I * Complex.sin (t * s))) s := by
  have h : HasDerivAt (fun z : ℂ => (t : ℂ) * z) t s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (t : ℂ)
  constructor
  · convert! h.csin.const_mul (-Complex.I) using 1
    ring
  · have e : (-Complex.I) * t * (-Complex.I * Complex.sin (t * s)) =
        -Complex.sin (t * s) * t := by
      calc
        _ = Complex.I * Complex.I * (t * Complex.sin (t * s)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [e]
    exact h.ccos

/-- The certificate gives the Schrödinger equation at every vertex. -/
theorem state_deriv (s : ℂ) (x : V) :
    HasDerivAt (fun z => C.state z x)
      ((((-Complex.I) • G.adjMatrix ℂ) *ᵥ C.state s) x) s := by
  obtain ⟨hs, hc⟩ := trig_pair t s
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  unfold state
  rw [C.adj_profile]
  unfold profile
  convert! (((hs.fun_pow (C.rank x)).fun_mul (hc.fun_pow (d - C.rank x))).const_mul
    (C.w x : ℂ)) using 1
  simp only [Nat.cast_mul, pow_succ]
  ring

variable [DecidableEq V]

theorem state_zero : C.state 0 = (C.w u : ℂ) • (Pi.single u 1 : V → ℂ) := by
  funext x
  by_cases hx : x = u
  · subst x
    simp [state, profile, (C.left u).mpr rfl]
  · have h : C.rank x ≠ 0 := mt (C.left x).mp hx
    simp [state, profile, zero_pow h, Pi.single_eq_of_ne hx]

theorem state_final :
    C.state ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ) =
      (C.w u : ℂ) • ((-Complex.I)^d • (Pi.single v 1 : V → ℂ)) := by
  have h : (t : ℂ) * ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
    have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.tpos.ne'
    push_cast
    field_simp
  funext x
  simp only [state, profile, h, Complex.cos_pi_div_two, Complex.sin_pi_div_two, mul_one]
  by_cases hx : x = v
  · subst x
    simp [(C.right v).mpr rfl, C.ends]
  · have hne : d - C.rank x ≠ 0 := by
      have hle := C.bound x
      have hne' := mt (C.right x).mp hx
      omega
    simp [zero_pow hne, Pi.single_eq_of_ne hx]

include C in
/-- Exact perfect state transfer at time π/(2t), with the phase explicitly given. -/
theorem transfer :
    (NormedSpace.exp (((-Complex.I) * ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ)) • G.adjMatrix ℂ)).mulVec
      (Pi.single u 1) = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  have h := solution_eq_exp ((-Complex.I) • G.adjMatrix ℂ) C.state C.state_deriv
    ((Real.pi / (2 * (t : ℝ)) : ℝ) : ℂ)
  rw [C.state_zero, C.state_final, Matrix.mulVec_smul, smul_smul,
      mul_comm _ (-Complex.I)] at h
  exact smul_right_injective (V → ℂ) (Nat.cast_ne_zero.mpr (C.pos u).ne' : (C.w u : ℂ) ≠ 0) h

end Certificate

end PST
end
end

-- PST.Edges
section
/-!
# Cubic size bound via the positive eigenvector

A certificate supplies a positive eigenvector with eigenvalue `t*d`. Each edge
contributes at least two to the sum of weight ratios over directed edges.
This gives a size estimate for every certified graph, without requiring any
separate layer-width hypothesis.
-/

namespace PST.Certificate
open Finset SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {d t : ℕ} (C : Certificate G u v d t)

theorem eigenvector (x : V) : (∑ y ∈ G.neighborFinset x, C.w y) = t * d * C.w x := by
  have e := congrArg₂ (· + ·) (C.lower x) (C.upper x)
  rw [← sum_add_distrib, ← add_mul, ← mul_add, Nat.add_sub_of_le (C.bound x)] at e
  rw [← e]
  refine sum_congr rfl fun y hy => ?_
  have h := C.step x y ((G.mem_neighborFinset x y).mp hy)
  split_ifs <;> omega

private theorem ratio (x : V) :
    (∑ y ∈ G.neighborFinset x, (C.w y : ℚ) / C.w x) = (t : ℚ) * d := by
  have hx : (0 : ℚ) < C.w x := by exact_mod_cast C.pos x
  simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, C.eigenvector, Nat.cast_mul,
    mul_inv_cancel_right₀ hx.ne']

private theorem ratio_swap :
    (∑ x, ∑ y ∈ G.neighborFinset x, (C.w x : ℚ) / C.w y) =
      (∑ x, ∑ y ∈ G.neighborFinset x, (C.w y : ℚ) / C.w x) := by
  simp only [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [adj_comm (v := x)]

private theorem rat_amgm {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a / b + b / a := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

include C in
/-- Twice the number of edges is bounded by the order times the quotient scale
times the distance. -/
theorem edges [DecidableEq V] : 2 * G.edgeFinset.card ≤ Fintype.card V * t * d := by
  have m : (∑ x, ∑ _ ∈ G.neighborFinset x, (2 : ℚ)) ≤
      (∑ x, ∑ y ∈ G.neighborFinset x, ((C.w y : ℚ)/C.w x + (C.w x : ℚ)/C.w y)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => rat_amgm ?_ ?_
    · exact_mod_cast C.pos y
    · exact_mod_cast C.pos x
  simp only [sum_add_distrib] at m
  rw [C.ratio_swap] at m
  simp only [C.ratio, sum_const, nsmul_eq_mul, card_univ, ← sum_mul, ← Nat.cast_sum,
    card_neighborFinset_eq_degree, sum_degrees_eq_twice_card_edges] at m
  have goal : ((2 * G.edgeFinset.card : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) * t * d := by
    linarith only [m]
  exact_mod_cast goal

include C in
/-- Specialization to a quadratic bound on the order. -/
theorem cubic [DecidableEq V] {c : ℕ} (bound : Fintype.card V ≤ c * d^2) :
    2 * G.edgeFinset.card ≤ c * t * d^3 := by
  refine C.edges.trans ?_
  calc
    _ ≤ c * d^2 * t * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by ring

end PST.Certificate
end

-- PST.Exchange
section
/-!
# Equal groups without conflicts (quadratic draft, Lemma 3.4)

Use bijections to a rectangular grid, with groups indexed by the first coordinate.
Changing a bijection by a transposition leaves all group sizes intact. The potential
is the number of ordered conflicting pairs in a common group.
-/

namespace PST
open Finset

variable {α : Type*} [Fintype α] {n r Δ : ℕ}

/-- Every group in a rectangular arrangement has the same number of entries. -/
theorem group_card (f : α ≃ Fin n × Fin r) (i : Fin n) :
    (univ.filter fun a => (f a).1 = i).card = r := by
  calc
    _ = (({i} : Finset (Fin n)) ×ˢ (univ : Finset (Fin r))).card := by
      apply Finset.card_equiv f
      intro a
      simp only [mem_filter, mem_product, mem_univ, mem_singleton, true_and, and_true]
    _ = r := by simp

/-- Objects forbidden as partners for a swap with `x` occur in just two unions:
groups meeting the neighbourhood of `x`, and neighbourhoods of its group members. -/
private theorem swap_partner (C : α → α → Prop) [DecidableRel C]
    (degree : ∀ x, (univ.filter (C x)).card ≤ Δ)
    (large : 2 * r * Δ < Fintype.card α)
    (f : α ≃ Fin n × Fin r) (x : α) :
    ∃ z, (∀ b, C x b → (f z).1 ≠ (f b).1) ∧
         (∀ b, (f b).1 = (f x).1 → ¬ C b z) := by
  classical
  let nbr (a : α) := univ.filter (C a)
  let grp (a : α) := univ.filter fun b => (f b).1 = (f a).1
  have gc : ∀ a, (grp a).card = r := fun a => group_card f (f a).1
  let A := (nbr x).biUnion grp
  let B := (grp x).biUnion nbr
  have ca : A.card ≤ Δ * r :=
    (card_biUnion_le_card_mul _ grp r (fun b _ => (gc b).le)).trans
      (Nat.mul_le_mul_right r (degree x))
  have cb : B.card ≤ r * Δ :=
    (card_biUnion_le_card_mul _ nbr Δ (fun b _ => degree b)).trans
      (Nat.mul_le_mul_right Δ (gc x).le)
  have small : (A ∪ B).card < (univ : Finset α).card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add ca cb)) ?_
    rw [card_univ, Nat.mul_comm Δ r, ← Nat.two_mul, ← Nat.mul_assoc]
    exact large
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨z, ?_, ?_⟩
  · intro b hxb he
    exact hz (mem_union_left _ (mem_biUnion.mpr
      ⟨b, mem_filter.mpr ⟨mem_univ _, hxb⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩))
  · intro b he hbz
    exact hz (mem_union_right _ (mem_biUnion.mpr
      ⟨b, mem_filter.mpr ⟨mem_univ _, he⟩, mem_filter.mpr ⟨mem_univ _, hbz⟩⟩))

/-- A rectangular arrangement avoiding a symmetric, irreflexive conflict relation.
The first coordinate is the group and the second is the position in it. -/
theorem conflict_free_grid (C : α → α → Prop) [DecidableRel C]
    (symm : ∀ a b, C a b → C b a) (irr : ∀ a, ¬ C a a)
    (degree : ∀ a, (univ.filter (C a)).card ≤ Δ)
    (size : Fintype.card α = n * r)
    (large : 2 * r * Δ < Fintype.card α) :
    ∃ f : α ≃ Fin n × Fin r, ∀ a b, C a b → (f a).1 ≠ (f b).1 := by
  classical
  let bad (f : α ≃ Fin n × Fin r) :=
    (univ : Finset (α × α)).filter fun p => C p.1 p.2 ∧ (f p.1).1 = (f p.2).1
  let f₀ : α ≃ Fin n × Fin r := Fintype.equivOfCardEq (by simpa using size)
  have ex : ∃ k : ℕ, ∃ f, (bad f).card = k := ⟨_, f₀, rfl⟩
  obtain ⟨f, hf⟩ := Nat.find_spec ex
  refine ⟨f, ?_⟩
  intro x y hxy he
  obtain ⟨z, avoid, safe⟩ := swap_partner C degree large f x
  have hzx : (f z).1 ≠ (f x).1 := fun h => avoid y hxy (h.trans he)
  let g := (Equiv.swap x z).trans f
  have gx : (g x).1 = (f z).1 := by simp [g]
  have gz : (g z).1 = (f x).1 := by simp [g]
  have fixed : ∀ a, a ≠ x → a ≠ z → g a = f a := by
    intro a hx hz
    simp [g, Equiv.swap_apply_of_ne_of_ne hx hz]
  -- Neither swapped object can belong to a new internal conflict.
  have unchanged : ∀ a b, C a b → (g a).1 = (g b).1 → a ≠ x ∧ a ≠ z := by
    intro a b hab eq
    constructor
    · intro ha
      subst a
      by_cases hx : b = x
      · subst b
        exact irr x hab
      by_cases hz : b = z
      · rw [hz, gx, gz] at eq
        exact hzx eq
      rw [gx, fixed b hx hz] at eq
      exact avoid b hab eq
    · intro ha
      subst a
      by_cases hx : b = x
      · rw [hx, gz, gx] at eq
        exact hzx eq.symm
      by_cases hz : b = z
      · subst b
        exact irr z hab
      rw [gz, fixed b hx hz] at eq
      exact safe b eq.symm (symm _ _ hab)
  have sub : bad g ⊆ bad f := by
    rintro ⟨a,b⟩ hp
    change (a,b) ∈ bad g at hp
    have h : C a b ∧ (g a).1 = (g b).1 := (mem_filter.mp hp).2
    obtain ⟨ha,ha'⟩ := unchanged a b h.1 h.2
    obtain ⟨hb,hb'⟩ := unchanged b a (symm _ _ h.1) h.2.symm
    refine mem_filter.mpr ⟨mem_univ _, h.1, ?_⟩
    change (f a).1 = (f b).1
    rw [← fixed a ha ha', ← fixed b hb hb']
    exact h.2
  have smaller : (bad g).card < (bad f).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset sub).mpr ⟨(x,y), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hxy, he⟩
    · intro hp
      exact (unchanged x y hxy (mem_filter.mp hp).2.2).1 rfl
  exact Nat.find_min ex (smaller.trans_eq hf) ⟨g, rfl⟩

/-- The exchange lemma in divisibility form, with explicit class sizes. -/
theorem exchange (C : α → α → Prop) [DecidableRel C]
    (symm : ∀ a b, C a b → C b a) (irr : ∀ a, ¬ C a a)
    (degree : ∀ a, (univ.filter (C a)).card ≤ Δ)
    (divides : r ∣ Fintype.card α) (large : 2 * r * Δ < Fintype.card α) :
    ∃ f : α → Fin (Fintype.card α / r),
      (∀ i, (univ.filter fun a => f a = i).card = r) ∧
      (∀ a b, C a b → f a ≠ f b) := by
  obtain ⟨f, hf⟩ := conflict_free_grid C symm irr degree
    (Nat.div_mul_cancel divides).symm large
  exact ⟨fun a => (f a).1, group_card f, hf⟩

namespace Packing

variable {γ : Type*} [Fintype γ] {w b β : ℕ}

/-- Objects are rows of `X`; entry `X a c` counts tokens of colour `c`. -/
def Clash (X : α → γ → ℕ) (a z : α) : Prop :=
  a ≠ z ∧ ∃ c, 0 < X a c ∧ 0 < X z c

/-- Double count clashes, using the multiplicities as upper bounds for indicators.
Here `b` is the final dyadic scale and `w` is the current bundle weight. -/
theorem clash_degree (X : α → γ → ℕ) [DecidableRel (Clash X)] (wt : γ → ℕ)
    (hb : 0 < b) (mass : ∀ a, (∑ c, X a c * wt c) = w)
    (budget : ∀ c, b * (∑ a, X a c) ≤ β * wt c) (a : α) :
    (univ.filter (Clash X a)).card ≤ β * w / b := by
  classical
  have count : (univ.filter (Clash X a)).card ≤ ∑ z, ∑ c, X a c * X z c := by
    rw [Finset.card_eq_sum_ones]
    refine le_trans (b := ∑ z ∈ univ.filter (Clash X a), ∑ c, X a c * X z c)
      (sum_le_sum ?_) (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
    intro z hz
    obtain ⟨c, ha, hz'⟩ := (mem_filter.mp hz).2.2
    exact (Nat.mul_pos ha hz').trans_le
      (single_le_sum (f := fun c => X a c * X z c) (fun _ _ => Nat.zero_le _) (mem_univ c))
  refine (Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_le_mul_right b count).trans ?_)
  rw [sum_comm, sum_mul, ← mass a, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_sum, Nat.mul_assoc, Nat.mul_comm _ b, Nat.mul_left_comm β]
  exact Nat.mul_le_mul_left _ (budget c)

/-- Group equally heavy bundles into rows of size r. At a sparse scale either all
colours have total multiplicity below eight, or a switch avoids shared colours. -/
theorem merge_equal (X : α → γ → ℕ) (wt : γ → ℕ)
    (hb : 0 < b) (mass : ∀ a, (∑ c, X a c * wt c) = w)
    (cap : ∀ a c, X a c ≤ 7) (budget : ∀ c, b * (∑ a, X a c) ≤ β * wt c)
    (size : Fintype.card α = n * r)
    (ok : β * w / b < 8 ∨ 2 * r * (β * w / b) < Fintype.card α) :
    ∃ Y : Fin n → γ → ℕ, (∀ i, (∑ c, Y i c * wt c) = r * w) ∧
      (∀ i c, Y i c ≤ 7) ∧ (∀ c, ∑ i, Y i c = ∑ a, X a c) := by
  classical
  have ef : ∃ f : α ≃ Fin n × Fin r,
      ∀ i c, (∑ a ∈ univ.filter (fun a => (f a).1 = i), X a c) ≤ 7 := by
    rcases ok with small | large
    · let f : α ≃ Fin n × Fin r := Fintype.equivOfCardEq (by simpa using size)
      refine ⟨f, fun i c => ?_⟩
      refine le_trans (b := ∑ a, X a c) (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) ?_
      by_cases hc : ∃ a, 0 < X a c
      · obtain ⟨a, ha⟩ := hc
        have hwt : wt c ≤ w := by
          rw [← mass a]
          exact (Nat.le_mul_of_pos_left _ ha).trans (single_le_sum
            (f := fun i => X a i * wt i) (fun _ _ => Nat.zero_le _) (mem_univ c))
        have H : (∑ a, X a c) ≤ β * w / b := by
          rw [Nat.le_div_iff_mul_le hb, Nat.mul_comm]
          exact (budget c).trans (Nat.mul_le_mul_left _ hwt)
        exact H.trans (Nat.le_of_lt_succ small)
      · have h0 : ∀ a, X a c = 0 := fun a =>
          Nat.eq_zero_of_not_pos (fun h => hc ⟨a, h⟩)
        simp [h0]
    · have hs : ∀ a z, Clash X a z → Clash X z a := by
        rintro a z ⟨hne, c, ha, hz⟩
        exact ⟨hne.symm, c, hz, ha⟩
      obtain ⟨f, hf⟩ := conflict_free_grid (Clash X) hs (fun _ h => h.1 rfl)
        (clash_degree X wt hb mass budget) size large
      refine ⟨f, fun i c => ?_⟩
      let S := univ.filter (fun a => (f a).1 = i)
      by_cases hc : ∃ a ∈ S, 0 < X a c
      · obtain ⟨a, ha, hpos⟩ := hc
        rw [sum_eq_single_of_mem a ha]
        · exact cap a c
        · intro z hz hne
          apply Nat.eq_zero_of_not_pos
          intro hz'
          exact hf z a ⟨hne, c, hz', hpos⟩
            ((mem_filter.mp hz).2.trans (mem_filter.mp ha).2.symm)
      · have h0 : (∑ a ∈ S, X a c) = 0 := sum_eq_zero fun a ha =>
          Nat.eq_zero_of_not_pos (fun h => hc ⟨a, ha, h⟩)
        exact h0.le.trans (Nat.zero_le _)
  obtain ⟨f, hf⟩ := ef
  refine ⟨fun i c => ∑ a ∈ univ.filter (fun a => (f a).1 = i), X a c,
    ?_, hf, fun c => sum_fiberwise univ (fun a => (f a).1) (fun a => X a c)⟩
  intro i
  simp only [sum_mul]
  rw [sum_comm]
  simp [mass, group_card f]

/-! Each stage remembers only its matrix of colour counts. A `Batch` at
exponent `k` has consumed the original tokens up to and including that level. -/

private structure Batch (e P : γ → ℕ) (k : ℕ) where
  m : ℕ
  X : Fin m → γ → ℕ
  mass : ∀ a, (∑ c, X a c * 2 ^ e c) = 2 ^ k
  cap : ∀ a c, X a c ≤ 7
  total : ∀ c, (∑ a, X a c) = if e c ≤ k then P c else 0
  fresh : (∑ c, if e c = k then P c else 0) ≤ m

variable {e P : γ → ℕ} {k K h : ℕ}

/-- At level `k`, add one singleton per original token of this weight to
the list of bundles carried in from smaller weights. -/
private theorem add_level (k : ℕ) (Y : Fin n → γ → ℕ)
    (mass : ∀ a, (∑ c, Y a c * 2 ^ e c) = 2 ^ k)
    (cap : ∀ a c, Y a c ≤ 7)
    (total : ∀ c, (∑ a, Y a c) = if e c < k then P c else 0) :
    Nonempty (Batch e P k) := by
  classical
  let D (c : γ) := if e c = k then P c else 0
  let A := Fin n ⊕ (Σ c, Fin (D c))
  let X : A → γ → ℕ := Sum.elim Y (fun a c => if a.1 = c then 1 else 0)
  let f : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨⟨Fintype.card A, fun a => X (f a), ?_, ?_, ?_, ?_⟩⟩
  · intro a
    change (∑ c, X (f a) c * 2 ^ e c) = 2 ^ k
    rcases (f a) with i | ⟨c, j⟩
    · exact mass i
    · have hk : e c = k := by
        by_contra hne
        have := j.isLt
        simp [D, hne] at this
      simp [X, hk]
  · intro a c
    change X (f a) c ≤ 7
    rcases (f a) with i | ⟨c', j⟩
    · exact cap i c
    · simp only [X, Sum.elim_inr]
      split <;> decide
  · intro c
    rw [Equiv.sum_comp f (fun a => X a c), Fintype.sum_sum_type, Fintype.sum_sigma]
    have hD : (∑ i, ∑ _ : Fin (D i), if i = c then 1 else 0 : ℕ) = D c := by
      rw [sum_eq_single_of_mem c (mem_univ _)]
      · simp
      · intro i _ hi
        simp [hi]
    simp only [X, Sum.elim_inl, Sum.elim_inr, total, hD]
    unfold D
    split_ifs <;> omega
  · simp [A, D]

private theorem batch_mass (B : Batch e P k) :
    B.m * 2 ^ k = ∑ c, (if e c ≤ k then P c else 0) * 2 ^ e c := by
  calc
    _ = ∑ a : Fin B.m, ∑ c, B.X a c * 2 ^ e c := by simp [B.mass]
    _ = _ := by rw [sum_comm]; simp only [← sum_mul, B.total]

/-- The unused original tokens all have weights divisible by the next level,
and so does the prescribed total. Thus the current batch has even size. -/
private theorem even_batch (B : Batch e P k) (hk : k < K)
    (total : (∑ c, P c * 2 ^ e c) = n * h * 2 ^ K) : 2 ∣ B.m := by
  have rest : 2 ^ (k+1) ∣ ∑ c, (if e c ≤ k then 0 else P c) * 2 ^ e c := by
    apply dvd_sum
    intro c _
    split
    · simp
    · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  have all : 2 ^ (k+1) ∣ ∑ c, P c * 2 ^ e c := by
    rw [total]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hk) _
  rw [← Nat.mul_dvd_mul_iff_right (show 0 < (2:ℕ)^k from Nat.pow_pos (by decide)),
    Nat.mul_comm 2, ← Nat.pow_succ, batch_mass B, Nat.dvd_add_iff_left rest,
    ← sum_add_distrib]
  convert all using 2
  split <;> simp

/-- If the conflict-degree estimate is at least eight, the original tokens at
this level alone give enough objects to make the switching argument work. -/
private theorem rich_batch (B : Batch e P k) (hb : 0 < b)
    (many : 16 ≤ (univ.filter (fun c => e c = k)).card)
    (rich : ∀ c, e c = k → 8 * b ≤ β * 2 ^ k → β * 2 ^ k ≤ 2 * P c * b)
    (big : 8 ≤ β * 2 ^ k / b) : 2 * 2 * (β * 2 ^ k / b) < B.m := by
  let S := univ.filter fun c => e c = k
  let q := β * 2 ^ k / b
  have hpair : ∀ c ∈ S, q ≤ 2 * P c := by
    intro c hc
    apply Nat.le_of_mul_le_mul_right _ hb
    exact (Nat.div_mul_le_self _ _).trans
      (rich c (mem_filter.mp hc).2 ((Nat.le_div_iff_mul_le hb).mp big))
  have hsum : 16 * q ≤ 2 * B.m := by
    apply le_trans (Nat.mul_le_mul_right q many)
    change S.card * q ≤ 2 * B.m
    calc
      _ = ∑ _ ∈ S, q := by simp
      _ ≤ ∑ c ∈ S, 2 * P c := sum_le_sum hpair
      _ = 2 * (∑ c, if e c = k then P c else 0) := by
        rw [← mul_sum, ← sum_filter]
      _ ≤ _ := Nat.mul_le_mul_left _ B.fresh
  change 2 * 2 * q < B.m
  change 8 ≤ q at big
  omega

/-- By induction: pair the previous batch, then add the fresh singletons. -/
private theorem all_levels (hb : 0 < b)
    (budget : ∀ c, b * P c ≤ β * 2 ^ e c)
    (many : ∀ j < K, 16 ≤ (univ.filter (fun c => e c = j)).card)
    (rich : ∀ c, e c < K → 8 * b ≤ β * 2 ^ e c → β * 2 ^ e c ≤ 2 * P c * b)
    (total : (∑ c, P c * 2 ^ e c) = n * h * 2 ^ K)
    (hk : k ≤ K) : Nonempty (Batch e P k) := by
  induction k with
  | zero =>
    exact add_level 0 (fun (_ : Fin 0) (_ : γ) => 0)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)
  | succ k ih =>
    obtain ⟨B⟩ := ih (Nat.le_of_succ_le hk)
    have even := even_batch B hk total
    have bound : ∀ c, b * (∑ a, B.X a c) ≤ β * 2 ^ e c := by
      intro c
      rw [B.total]
      split
      · exact budget c
      · simp
    have ok : β * 2 ^ k / b < 8 ∨ 2 * 2 * (β * 2 ^ k / b) < Fintype.card (Fin B.m) := by
      apply or_iff_not_imp_left.mpr
      intro hq
      rw [Fintype.card_fin]
      refine rich_batch B hb (many _ hk) ?_ (Nat.le_of_not_lt hq)
      intro c he
      have hc := rich c (he.trans_lt hk)
      rw [he] at hc
      exact hc
    have size : Fintype.card (Fin B.m) = (B.m / 2) * 2 := by
      rw [Fintype.card_fin, Nat.div_mul_cancel even]
    obtain ⟨Y, hm, hcap, ht⟩ := merge_equal B.X (fun c => 2 ^ e c)
      hb B.mass B.cap bound size ok
    apply add_level (k+1) Y _ hcap
    · intro c
      simp only [ht, B.total, Nat.lt_succ_iff]
    · intro a
      rw [hm, Nat.pow_succ, Nat.mul_comm]

/-- Full largest-column packing, §3.5.

`e c` is the dyadic exponent of row (colour) `c`, `P c` its remaining
token count, `b` the largest box value and `2^K` the largest row weight.
With the bounds from the earlier stages, all remaining tokens fit in exactly
`n` boxes of capacity `h * 2^K`, with at most seven of each colour per box.
The matrix is oriented boxes first. The proof includes `K = 0`. -/
theorem top_boxes (e P : γ → ℕ) (hb : 0 < b) (hh : 0 < h)
    (maxexp : ∀ c, e c ≤ K)
    (budget : ∀ c, b * P c ≤ β * 2 ^ e c)
    (many : ∀ j < K, 16 ≤ (univ.filter (fun c => e c = j)).card)
    (rich : ∀ c, e c < K → 8 * b ≤ β * 2 ^ e c → β * 2 ^ e c ≤ 2 * P c * b)
    (total : (∑ c, P c * 2 ^ e c) = n * h * 2 ^ K)
    (large : 2 * (β * 2 ^ K / b) < n) :
    ∃ Y : Fin n → γ → ℕ, (∀ i, (∑ c, Y i c * 2 ^ e c) = h * 2 ^ K) ∧
      (∀ i c, Y i c ≤ 7) ∧ (∀ c, ∑ i, Y i c = P c) := by
  obtain ⟨B⟩ := all_levels hb budget many rich total (le_refl K)
  have used : ∀ c, ∑ a, B.X a c = P c := by
    intro c
    rw [B.total, if_pos (maxexp c)]
  have m : B.m = n * h := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (2:ℕ)^K from Nat.pow_pos (by decide))
    rw [batch_mass B, ← total]
    simp [maxexp]
  have bound : ∀ c, b * (∑ a, B.X a c) ≤ β * 2 ^ e c := by
    simpa only [used] using budget
  have size : Fintype.card (Fin B.m) = n * h := by rw [Fintype.card_fin, m]
  have big : 2 * h * (β * 2 ^ K / b) < Fintype.card (Fin B.m) := by
    rw [size, Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right large hh
  obtain ⟨Y, hm, hcap, ht⟩ := merge_equal B.X (fun c => 2 ^ e c) hb B.mass B.cap
    bound size (Or.inr big)
  exact ⟨Y, hm, hcap, fun c => (ht c).trans (used c)⟩

end Packing
end PST
end

-- PST.Expansion
section
namespace PST
open Finset

private theorem class_count (f : Layer) (j : ℕ) :
    Budget.mult f.w (2^j) = f.count j := by
  unfold Budget.mult Layer.count Layer.w
  simp only [Fintype.card_subtype, Nat.pow_right_injective (by decide : 2 ≤ 2) |>.eq_iff]

/-- Select D = u·2^m, the largest weight ≤ F and ≤ L/4. -/
private theorem choose_denomination {u F L : ℕ} (hu : 0 < u)
    (huF : u ≤ F) (huL : 4*u ≤ L) :
    ∃ m : ℕ, u * 2^m ≤ F ∧ 4*(u*2^m) ≤ L ∧
      (u*2^m < F → L < 8*(u*2^m) ∨ F < 2*(u*2^m)) := by
  let a := min (F/u) (L/(4*u))
  have hpos : 0 < a := by
    exact Nat.lt_min.mpr ⟨Nat.div_pos huF hu, Nat.div_pos huL (by omega)⟩
  let m := Nat.log 2 a
  have h₁ : 2^m ≤ a := Nat.pow_log_le_self _ hpos.ne'
  have h₂ : a < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h₃ := Nat.le_min.mp h₁
  have ha := (Nat.le_div_iff_mul_le hu).mp h₃.1
  have hb := (Nat.le_div_iff_mul_le (show 0 < 4*u by omega)).mp h₃.2
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm]; exact ha
  · rw [← Nat.mul_assoc, Nat.mul_comm]; exact hb
  · intro _
    rcases (show F/u < 2^(m+1) ∨ L/(4*u) < 2^(m+1) from by unfold a at h₂; omega) with h | h
    · right
      rw [Nat.div_lt_iff_lt_mul hu] at h
      rw [show 2*(u*2^m) = 2^(m+1)*u by ring]
      exact h
    · left
      rw [Nat.div_lt_iff_lt_mul (show 0 < 4*u by omega)] at h
      rw [show 8*(u*2^m) = 2^(m+1)*(4*u) by ring]
      exact h

/-- All the residual columns of one lower stage can be allocated using
pairs from eligible rows, with both individual and total request bounds. -/
theorem expansion {d i H j L k T residue : ℕ} {f : Layer} (hf : Good d (i-1) f)
    (hi : 2 ≤ i) (hd : 2*i ≤ d) (_hH : f.K < H) (hh : 128*(4*i*2^H) ≤ M d*2^f.K)
    (hj : j < H) (hL : L = 4*i*2^j) (hk : k = Budget.boxes T L residue)
    (hnum : k < 9*M d) (hT : T < 32*M d*2^f.K) (R : Fin k → ℕ)
    (hR : ∀ y, R y ≤ L) (hdiv : ∀ y, 2*2^(min j f.K) ∣ R y) :
    ∃ B : Fin f.n → Fin k → ℕ, (∀ y, ∑ x, 2* B x y * f.w x = R y) ∧
      (∀ x y, B x y ≠ 0 → 2^(min j f.K) ≤ f.w x ∧ 4*f.w x ≤ L) ∧
      (∀ x y, B x y ≤ 3) ∧
      (∀ x, f.e x < f.K → 128*(1+2*(∑ y,B x y)) ≤ M d) ∧
      (∀ x, f.e x=f.K → 1+2*(∑ y,B x y) < 100) := by
  let u := 2^(min j f.K)
  have hu : 0 < u := Nat.pow_pos (by decide)
  have huF : u ≤ 2^f.K := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have huL : 4*u ≤ L := by
    rw [hL]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
  obtain ⟨m, hmax, hcap, hlargest⟩ := choose_denomination hu huF huL
  have he : u*2^m = 2^(min j f.K + m) := (Nat.pow_add _ _ _).symm
  have S : Budget.FillSetup f.w u m (2^f.K) L (M d) T residue R := by
    refine ⟨hu, hmax, ?_, hk, hR, hdiv, ?_, ?_, ?_, by omega, ?_, hnum, hT⟩
    · intro h
      rcases hlargest h with h' | h'
      · exact h'
      · rw [he] at h h'
        have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
        have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) h₁
        rw [Nat.pow_succ, Nat.mul_comm] at h₂
        omega
    · intro a ha
      rw [show u*2^a = 2^(min j f.K + a) by rw [Nat.pow_add], class_count]
      apply hf.low
      rw [he] at hmax
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hmax
      omega
    · rw [class_count]; exact hf.top
    · unfold M; omega
    · have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      have h₂ := Nat.mul_le_mul_left (4*i) h₁
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hL] at h₂
      omega
  refine ⟨Budget.fill f.w u m R, S.exact_fill, ?_, ?_, ?_, ?_⟩
  · intro x y hn
    rcases Budget.fill_row (m := m) (f := f.w) R x hu with hz | ⟨a, ha, _, hv, _⟩
    · exact False.elim (hn (hz y))
    · rw [hv]
      exact ⟨Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)),
        Nat.le_trans (Nat.mul_le_mul_left 4
          (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) ha))) hcap⟩
  · intro x y
    rcases Nat.lt_or_eq_of_le (hf.cap x) with h | h
    · have h₁ := (S.minor x ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h)).1 y
      omega
    · have h₁ := (S.major x (by unfold Layer.w; rw [h])).1 y
      omega
  · intro x h
    exact (S.minor x ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr h)).2
  · intro x h
    exact (S.major x (by unfold Layer.w; rw [h])).2

end PST
end

-- PST.Lower
section
/-!
# Lower-stage interface, §§3.2–3.4 and 3.6

The lower columns are indexed by `Fin s` and have exponents below `H`.
The column counts, congruence, and exact remaining budgets in this interface
are sufficient to complete the entire step; see `PST.extension_of_lower`.
-/

namespace PST
open Finset

/-- Output of the lower stages, before the largest columns are formed.
`P` counts the remaining tokens in units of the largest box value. -/
structure LowerData (d i : ℕ) (f : Layer) (H : ℕ) where
  s : ℕ
  E : Fin s → ℕ
  A : Fin f.n → Fin s → ℕ
  P : Fin f.n → ℕ
  size : s ≤ f.n / 2 + 8196 * H
  below : ∀ j, E j < H
  low : ∀ k < H, 8192 ≤ (univ.filter fun j => E j = k).card
  high : ∀ k < H, (univ.filter fun j => E j = k).card ≤ 9 * M d
  cap : ∀ x j, A x j ≤ 7
  col : ∀ j, ∑ x, A x j * f.w x = 4 * i * 2 ^ E j
  row : ∀ x, (∑ j, A x j * 2 ^ E j) + P x * 2 ^ H = beta d i * f.w x
  rich : ∀ x, f.e x < f.K → 8 * 2 ^ H ≤ beta d i * f.w x →
      beta d i * f.w x ≤ 2 * P x * 2 ^ H
  residue : (2 ^ H)^2 ∣ Q d i - ∑ j, (2 ^ E j)^2

/-- The lower-stage construction statement. All scale conditions are
denominator-cleared; the coefficients are `α = 4i` and `β = beta d i`. -/
def LowerExtension : Prop :=
  ∀ (d i : ℕ), 2 ≤ i → 2*i ≤ d → ∀ f : Layer, Good d (i-1) f →
  ∀ H : ℕ, f.K < H →
    4*M d*(2^H)^2 ≤ Q d i → Q d i < 16*M d*(2^H)^2 →
    256*2^f.K ≤ 4*i*2^H → 128*(4*i*2^H) ≤ M d*2^f.K →
    256*2^H ≤ beta d i*2^f.K → 128*(beta d i*2^f.K) ≤ M d*2^H →
    Nonempty (LowerData d i f H)

end PST
end

-- PST.Flatten
section
/-!
# From the history of the construction to a single lower block

Index the columns first by their level and then within each level. A bijection
with a finite initial interval packages the batches as one matrix.
-/

namespace PST

open Finset

variable {d i H : ℕ} {f : Layer}

theorem Batch.cost_sum (b : ℕ → Batch f) (x : Fin f.n) (j : ℕ) :
    Batch.cost b x j = ∑ k ∈ range j, (b k).use x * 2^k := by
  unfold Batch.cost
  induction j with
  | zero => simp [Budget.spent]
  | succ j ih => rw [sum_range_succ, Budget.spent, ih]

theorem History.rich (s : History d i f H) (hd : 2*i ≤ d)
    (x : Fin f.n) (h : f.e x < f.K) (hr : 8 * 2^H ≤ beta d i * f.w x) :
    beta d i * f.w x ≤ 2 * s.P H x * 2^H := by
  have hb : M d ≤ 8 * beta d i := by unfold M beta; omega
  have hv := Budget.rich_poor (U := fun k => (s.b k).use x) (P := s.P H x)
    (w := f.w x) (j := H) hb (fun k hk => s.early k hk x h)
      (fun k hk => s.late k hk x h) ((add_comm _ _).trans (s.row x))
  rw [mul_assoc]
  exact (hv.2.1 hr).1

theorem flatten (hi : 2 ≤ i) (hd : 2*i ≤ d) (s : History d i f H) :
    Nonempty (LowerData d i f H) := by
  let I := Σ k : Fin H, Fin (s.b k).n
  let π := (Fintype.equivFin I).symm
  let E : Fin (Fintype.card I) → ℕ := fun j => (π j).1.val
  let A : Fin f.n → Fin (Fintype.card I) → ℕ :=
    fun x j => (s.b (E j)).A x (π j).2
  have reindex (φ : (k : ℕ) → Fin (s.b k).n → ℕ) :
      (∑ j, φ (E j) (π j).2) = ∑ k ∈ range H, ∑ z, φ k z := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ z, φ k z)]
    refine Eq.trans (π.sum_comp (fun p : I => φ p.1 p.2)) ?_
    exact Fintype.sum_sigma _
  have counts (k : ℕ) (hk : k < H) :
      (univ.filter fun j => E j = k).card = (s.b k).n := by
    have count := reindex (fun a _ => if a = k then 1 else 0)
    rw [card_eq_sum_ones, sum_filter, count]
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp
    · intro a _ hne
      simp [hne]
  refine ⟨⟨Fintype.card I, E, A, s.P H, ?_, fun j => (π j).1.isLt, ?_, ?_,
    fun x j => s.cap _ (π j).1.isLt x _, fun j => s.col _ (π j).1.isLt _,
    ?_, s.rich hd, ?_⟩⟩
  · have sz : Fintype.card I = ∑ k ∈ range H, (s.b k).n := by
      simpa using reindex (fun _ _ => 1)
    rw [sz]
    exact s.price hi
  · intro k hk
    rw [counts k hk]
    exact (s.count k hk).1
  · intro k hk
    rw [counts k hk]
    exact (s.count k hk).2.le
  · intro x
    have c := reindex (fun k z => (s.b k).A x z * 2^k)
    simp only [← sum_mul] at c
    unfold A
    rw [c]
    simpa only [Batch.cost_sum, Batch.use] using s.row x
  · have m := reindex (fun k _ => (2^k)^2)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at m
    rw [m, ← s.norm, Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _

end PST
end

-- PST.Request
section
namespace PST

/-- Interface between the combinatorics inside one batch and the induction. -/
structure Request {d i j : ℕ} {f : Layer} (s : History d i f j) (a : Batch f) : Prop where
  number : a.n = Budget.boxes (forced f (s.P j)) (4*i*2^j) s.r
  cap : ∀ x y, a.A x y ≤ 7
  col : ∀ y, ∑ x, a.A x y * f.w x = 4*i*2^j
  odd : ∀ x, a.use x % 2 = s.P j x % 2
  early : ∀ x, f.e x < f.K → 2^j ≤ f.w x → 128*a.use x ≤ M d
  late : ∀ x, f.e x < f.K → f.w x < 2^j → 8*2^j ≤ beta d i*f.w x → a.use x ≤ 3
  poor : ∀ x, f.e x < f.K → f.w x < 2^j → beta d i*f.w x < 8*2^j → a.use x ≤ s.P j x
  top : ∀ x, f.e x = f.K → a.use x < 100
  eligible : ∀ x, 4*i*2^j < 4*f.w x → a.use x = 0

end PST
end

-- PST.Pay
section
namespace PST

/-- Every proposed request can be paid. The argument only uses the
pre-existing payment history and the newly proposed demands; it does
not assume the existence of the next stage. -/
theorem pay {d i j H : ℕ} {f : Layer} {a : Batch f} (s : History d i f j)
    (ha : Request s a) (hf : Good d (i-1) f) (hd : 2*i ≤ d) (hj : j < H)
    (hp : 256*2^H ≤ beta d i*2^f.K) (x : Fin f.n) : a.use x ≤ s.P j x := by
  have hrow : s.P j x * 2^j + Budget.spent (fun k => (s.b k).use x) j =
      beta d i * f.w x := by
    rw [Nat.add_comm]
    exact s.row x
  have hβ : M d ≤ 8*beta d i := by unfold M beta; omega
  rcases Nat.lt_or_eq_of_le (hf.cap x) with he | he
  · by_cases hw : 2^j ≤ f.w x
    · have hs := Budget.spent_bound (U := fun k => (s.b k).use x)
        (a := 128) (M := M d) (j := j)
        (fun k hk => s.early k hk x he ((Nat.pow_le_pow_right (by decide) hk.le).trans hw))
      have h₁ := Nat.mul_le_mul_right (2^j) (ha.early x he hw)
      have h₂ := Nat.mul_le_mul_left (M d) hw
      have h₃ := Nat.mul_le_mul_right (f.w x) hβ
      rw [Nat.mul_assoc] at h₁ h₃
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := j))
      omega
    · have hlt := Nat.lt_of_not_le hw
      rcases Nat.lt_or_ge (beta d i * f.w x) (8 * 2^j) with hpoor | hr
      · exact ha.poor x he hlt hpoor
      · have h₁ := (Budget.rich_poor (U := fun k => (s.b k).use x) hβ
          (fun k hk => s.early k hk x he)
          (fun k hk => s.late k hk x he) hrow).2.1 hr
        exact (ha.late x he hlt hr).trans (Nat.le_trans (by decide : 3 ≤ 4) h₁.2)
  · rw [Layer.w, he] at hrow
    have htop := Budget.top_available (U := fun k => (s.b k).use x)
      (fun k hk => s.top k hk x he)
      ((Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide) hj.le)).trans hp) hrow
    have := ha.top x he
    omega

end PST
end

-- PST.Make
section
/-!
# One request at a lower scale of the quadratic construction

The matrix is the sum of the parity correction and twice the matrix of
residual pair requests. A small row participates only in the correction;
all higher rows contribute at most one correction token.
-/

namespace PST
open Finset

private theorem available_at {d i j : ℕ} {f : Layer} (hd : 2*i ≤ d)
    (s : History d i f j) (x : Fin f.n) (hx : f.e x < f.K) :
    (8 * 2^j ≤ beta d i * f.w x → 4 ≤ s.P j x) ∧
    (beta d i * f.w x < 8 * 2^j → s.P j x ≤ 7) := by
  have hβ : M d ≤ 8 * beta d i := by unfold M beta; omega
  have hrow := s.row x
  rw [Nat.add_comm] at hrow
  have h := Budget.rich_poor (U := fun k => (s.b k).use x) hβ
    (fun k hk => s.early k hk x hx) (fun k hk => s.late k hk x hx) hrow
  exact ⟨fun h' => (h.2.1 h').2, h.2.2⟩

private theorem rich_above {d i j : ℕ} {f : Layer} (hf : Good d (i-1) f) (hd : 2*i ≤ d)
    (s : History d i f j) (x : Fin f.n) (h : 8*2^j ≤ beta d i*f.w x) :
    Coins.RichAbove f.w (s.P j) (min j f.K) x := by
  intro p hp hp'
  have hpK := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp'
  have hlow := hf.low p (by omega)
  obtain ⟨z, hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8192) hlow)
  have hz' := (mem_filter.mp hz).2
  have hw : f.w z = 2 ^ p := by unfold Layer.w; rw [hz']
  have hv : 8 * 2^j ≤ beta d i * f.w z :=
    h.trans (Nat.mul_le_mul_left _ (le_of_lt (hp.trans_eq hw.symm)))
  exact ⟨z, hw, (by decide : 2 ≤ 4).trans ((available_at hd s z (by omega)).1 hv)⟩

theorem make_request {d i H j : ℕ} {f : Layer} (hf : Good d (i-1) f)
    (hi : 2 ≤ i) (hd : 2*i ≤ d) (hH : f.K < H)
    (hh : 128*(4*i*2^H) ≤ M d*2^f.K) (hj : j < H) (s : History d i f j)
    (par : ∀ x, s.P j x % 2 ≠ 0 → 8*f.w x ≤ 4*i*2^j)
    (hnum : Budget.boxes (forced f (s.P j)) (4*i*2^j) s.r < 9*M d)
    (hT : forced f (s.P j) < 32*M d*2^f.K) : ∃ a, Request s a := by
  let L := 4*i*2^j
  let u := 2^(min j f.K)
  let k := Budget.boxes (forced f (s.P j)) L s.r
  have hub : u ≤ 2^j := Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have huF : u ≤ 2^f.K := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  have hu : 0 < u := Nat.pow_pos (by decide)
  have hL : 4*u ≤ L := Nat.mul_le_mul (by omega) hub
  have hdiv : 2*u ∣ L := by
    have div : u ∣ 2^j := pow_dvd_pow 2 (min_le_left _ _)
    exact Nat.mul_dvd_mul (by exact dvd_mul_of_dvd_left (by decide : 2 ∣ 4) i) div
  have htot : 2*u ∣ ∑ x, s.P j x * f.w x := by
    rw [s.mass]
    exact dvd_mul_of_dvd_left hdiv _
  have hspec := Budget.boxes_spec (T := forced f (s.P j)) (residue := s.r) (show 0 < L by omega)
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 8192) hspec.1
  have hvol : 4*u + 2 * forced f (s.P j) ≤ k * L := by
    have h := hspec.2.2.1
    unfold k
    omega
  have hpar (x) (h : s.P j x % 2 ≠ 0) : 2 * f.w x ≤ L := by
    have h' : 8 * f.w x ≤ L := par x h
    omega
  obtain ⟨A, R, hR, hA⟩ := Coins.correct_and_pack
    (fun x => ⟨f.e x, rfl⟩) hpar hk hL hdiv htot hvol
  obtain ⟨B, hB, hBpos, hBcap, hBmin, hBmax⟩ :=
    expansion hf hi hd hH hh hj (L := L) rfl (T := forced f (s.P j)) (residue := s.r)
      rfl hnum hT R (fun y => (hR y).1) (fun y => (hR y).2.1)
  let a : Batch f := ⟨k, fun x y => A x y + 2 * B x y⟩
  have use (x) : a.use x = (∑ y, A x y) + 2 * (∑ y, B x y) := by
    unfold Batch.use
    simp only [a, sum_add_distrib, mul_sum]
    rfl
  have low (x) (hx : f.w x < u) : a.use x = ∑ y, A x y := by
    have hz (y) : B x y = 0 := by
      by_contra hn
      exact not_le.mpr hx (hBpos x y hn).1
    simp [use, hz]
  have low_iff (x) (hx : f.e x < f.K) (hb : f.w x < 2^j) : f.w x < u := by
    have hxj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hb
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (lt_min hxj hx)
  have low_bound (x) (hx : f.w x < u) : a.use x ≤ 7 := by
    rw [low x hx]
    have hxK : f.e x < f.K :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hx.trans_le huF)
    by_cases hr : 8*2^j ≤ beta d i*f.w x
    · exact ((hA x).2.2.2 hx (rich_above hf hd s x hr)).trans (by decide)
    exact (hA x).1.trans ((available_at hd s x hxK).2 (lt_of_not_ge hr))
  refine ⟨a, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : f.w x < u
    · exact (single_le_sum_of_canonicallyOrdered (f := a.A x) (mem_univ y)).trans (low_bound x hx)
    have hle := single_le_sum_of_canonicallyOrdered (f := A x) (mem_univ y)
    rw [(hA x).2.2.1 (le_of_not_gt hx)] at hle
    change A x y + 2 * B x y ≤ 7
    have := hBcap x y
    omega
  · intro y
    change (∑ x, (A x y + 2 * B x y) * f.w x) = L
    simp only [Nat.add_mul, sum_add_distrib, hB]
    exact (hR y).2.2
  · intro x
    rw [use]
    have := (hA x).2.1
    omega
  · intro x hx hb
    rw [use, (hA x).2.2.1 (hub.trans hb)]
    have := hBmin x hx
    omega
  · intro x hx hb hr
    have hlow := low_iff x hx hb
    rw [low x hlow]
    exact (hA x).2.2.2 hlow (rich_above hf hd s x hr)
  · intro x hx hb _
    rw [low x (low_iff x hx hb)]
    exact (hA x).1
  · intro x hx
    have hxw : u ≤ f.w x := by unfold Layer.w; rwa [hx]
    rw [use, (hA x).2.2.1 hxw]
    have := hBmax x hx
    omega
  · intro x hx
    have hlt : L < 4 * f.w x := hx
    have hz (y) : B x y = 0 := by
      by_contra hn
      exact not_le.mpr hlt (hBpos x y hn).2
    have hp : s.P j x % 2 = 0 := by
      by_contra hn
      have : 8 * f.w x ≤ L := par x hn
      omega
    rw [use, (hA x).2.2.1 (show u ≤ f.w x by omega)]
    simp [hz, hp]

end PST
end

-- PST.Join
section
/-!
# Joining lower and largest columns

The only input concerning allocation below the top scale is `LowerData`.
Bounding the geometric cost of those columns leaves enough largest boxes.
Double counting computes the remaining mass, so `Packing.top_boxes` applies.
-/

namespace PST
open Finset
namespace LowerData

variable {d i H n h : ℕ} {f : Layer} (L : LowerData d i f H)

/-- Sum the lower multiplicity bound against the squares of the dyadic values. -/
theorem small_mass :
    (∑ j, (2 ^ L.E j)^2) ≤ 3 * M d * (2^H)^2 := by
  have hm : ∀ j ∈ univ, L.E j ∈ range H := fun j _ => mem_range.mpr (L.below j)
  have sq (k : ℕ) : ((2:ℕ)^k)^2 = 4^k := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  simp only [sq]
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ range H, 9 * M d * 4 ^ k := by
      refine sum_le_sum fun k hk => ?_
      calc
        _ = ∑ _j ∈ univ.filter (fun j => L.E j = k), 4^k := by
          refine sum_congr rfl fun j hj => ?_
          rw [(mem_filter.mp hj).2]
        _ ≤ _ := by
          simpa using Nat.mul_le_mul_right (4^k) (L.high k (mem_range.mp hk))
    _ ≤ _ := by
      rw [← mul_sum]
      have hg := Scale.geo H 4
      linarith only [congrArg (fun t => t * M d) hg, Nat.zero_le (M d)]

/-- The residue yields an exact integer number of remaining boxes. -/
theorem box_count (lo : 4 * M d * (2^H)^2 ≤ Q d i)
    (hi : Q d i < 16 * M d * (2^H)^2) :
    ∃ n, M d ≤ n ∧ n < 16 * M d ∧
      (∑ j, (2 ^ L.E j)^2) + n * (2^H)^2 = Q d i := by
  obtain ⟨n, hn⟩ := L.residue
  rw [mul_comm] at hn
  have h : (∑ j, (2 ^ L.E j)^2) + n * (2^H)^2 = Q d i := by
    have low := L.small_mass
    rw [mul_assoc] at low lo
    omega
  refine ⟨n, ?_, ?_, h⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < ((2:ℕ)^H)^2 by positivity)
    have low := L.small_mass
    rw [mul_assoc] at low lo
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := ((2:ℕ)^H)^2)
    omega

/-- Double count lower incidences with weight equal to the product of their
endpoint values, then cancel one factor of the largest box value. -/
theorem remaining_mass (hf : Good d (i-1) f) (hi : 2 ≤ i)
    (defh : h * 2^f.K = 4*i*2^H)
    (count : (∑ j, (2 ^ L.E j)^2) + n * (2^H)^2 = Q d i) :
    (∑ x, L.P x * f.w x) = n*h*2^f.K := by
  have all : (∑ x, ((∑ j, L.A x j * 2 ^ L.E j) + L.P x * 2 ^ H) * f.w x)
      = 4*i * Q d i := by
    simp only [L.row, mul_assoc (beta d i), ← sq, ← mul_sum, hf.norm]
    exact (Q_step d i (by omega)).symm
  have cols : (∑ x, (∑ j, L.A x j * 2 ^ L.E j) * f.w x)
      = 4*i * ∑ j, (2 ^ L.E j)^2 := by
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    calc
      _ = (∑ x, L.A x j * f.w x) * 2 ^ L.E j := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _
      _ = _ := by rw [L.col, sq, mul_assoc]
  simp only [add_mul, sum_add_distrib, cols] at all
  rw [← count, mul_add] at all
  have rem := Nat.add_left_cancel all
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2:ℕ)^H by positivity)
  calc
    _ = ∑ x, L.P x * 2 ^ H * f.w x := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _
    _ = _ := by rw [rem, mul_assoc n, defh]; ring

/-- Put two lists of exponents back into a single finite layer. -/
def append (n : ℕ) : Layer :=
  ⟨L.s + n, (Sum.elim L.E (fun _ : Fin n => H)) ∘ finSumFinEquiv.symm, H⟩

theorem append_sum (n : ℕ) (φ : ℕ → ℕ) :
    (∑ j, φ ((L.append n).e j)) = (∑ j, φ (L.E j)) + n * φ H := by
  let F : Fin L.s ⊕ Fin n → ℕ := fun j => φ (Sum.elim L.E (fun _ => H) j)
  change (∑ j, F (finSumFinEquiv.symm j)) = _
  rw [Equiv.sum_comp, Fintype.sum_sum_type]
  simp [F]

theorem append_count (n k : ℕ) :
    (L.append n).count k =
    (univ.filter (fun j => L.E j = k)).card + (if H = k then n else 0) := by
  simpa [Layer.count, mul_ite] using L.append_sum n (fun a => if a = k then 1 else 0)

theorem append_good (lo : M d ≤ n) (hi : n < 16 * M d) (big : 8192 ≤ M d)
    (count : (∑ j, (2 ^ L.E j)^2) + n * (2^H)^2 = Q d i) :
    Good d i (L.append n) := by
  have top : (L.append n).count H = n := by
    rw [L.append_count]
    have empty : (univ.filter (fun j => L.E j = H)) = ∅ := by
      ext j
      simp [(L.below j).ne]
    simp [empty]
  refine ⟨(L.append_sum n (fun a => (2^a)^2)).trans count, ?_, ?_, ?_, lo.trans_eq top.symm⟩
  · intro j
    change Sum.elim L.E (fun _ : Fin n => H) (finSumFinEquiv.symm j) ≤ H
    cases finSumFinEquiv.symm j with
    | inl x => exact (L.below x).le
    | inr x => exact le_refl H
  · intro k hk
    rcases lt_or_eq_of_le (show k ≤ H from hk) with lt | rfl
    · rw [append_count, if_neg lt.ne', add_zero]
      exact L.low k lt
    · rw [top]
      exact big.trans lo
  · intro k hk
    rcases lt_or_eq_of_le (show k ≤ H from hk) with lt | rfl
    · rw [append_count, if_neg lt.ne', add_zero]
      exact (L.high k lt).trans (Nat.mul_le_mul_right _ (by decide))
    · rw [top]
      exact hi.le

/-- Horizontal concatenation of the two incidence matrices. -/
theorem append_block (Y : Fin n → Fin f.n → ℕ)
    (mass : ∀ a, (∑ x, Y a x * f.w x) = 4 * i * 2 ^ H)
    (cap : ∀ a x, Y a x ≤ 7) (spent : ∀ x, ∑ a, Y a x = L.P x) :
    Block d i f (L.append n) := by
  let Z := fun x => Sum.elim (L.A x) (fun a => Y a x)
  let E := Sum.elim L.E (fun _ : Fin n => H)
  refine ⟨fun x j => Z x (finSumFinEquiv.symm j), ?_, ?_, ?_⟩
  · intro x j
    change Z x (finSumFinEquiv.symm j) ≤ 7
    cases finSumFinEquiv.symm j with
    | inl y => exact L.cap x y
    | inr a => exact cap a x
  · intro j
    change (∑ x, Z x (finSumFinEquiv.symm j) * f.w x) =
      4*i * 2 ^ E (finSumFinEquiv.symm j)
    cases finSumFinEquiv.symm j with
    | inl y => exact L.col y
    | inr a => exact mass a
  · intro x
    let W : Fin L.s ⊕ Fin n → ℕ := fun j => Z x j * 2 ^ E j
    change (∑ j, W (finSumFinEquiv.symm j)) = _
    rw [Equiv.sum_comp, Fintype.sum_sum_type]
    simp only [W, Z, E, Sum.elim_inl, Sum.elim_inr, ← sum_mul, spent, L.row]

end LowerData

/-- Reduce the full layer extension to just the lower stages. No bound or
existence assumption on the remaining boxes is needed in that interface. -/
theorem extension_of_lower (lower : LowerExtension) : Extension := by
  intro d i hi hid f hf
  obtain ⟨H, h, hs⟩ := Good.scale hf hi hid
  have big : 8192 ≤ M d := by unfold M; omega
  have hp : 0 < h := lt_of_lt_of_le (by decide) hs.hlo
  have bp : 0 < (2:ℕ)^H := Nat.pow_pos (by decide)
  have hlo : 256 * 2^f.K ≤ 4*i*2^H := by
    rw [← hs.hdef]
    exact Nat.mul_le_mul_right _ hs.hlo
  have hhi : 128*(4*i*2^H) ≤ M d*2^f.K := by
    rw [← hs.hdef, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hs.hhi
  obtain ⟨L⟩ := lower d i hi hid f hf H hs.grows hs.lower hs.upper hlo hhi hs.plo hs.phi
  obtain ⟨n, lo, up, count⟩ := L.box_count hs.lower hs.upper
  have budget : ∀ x, 2^H * L.P x ≤ beta d i * 2^f.e x := by
    intro x
    change _ ≤ beta d i * f.w x
    rw [← L.row, mul_comm]
    exact Nat.le_add_left _ _
  have large : 2 * (beta d i * 2^f.K / 2^H) < n := by
    have p := Nat.mul_le_mul_left 128 (Nat.div_mul_le_self (beta d i * 2^f.K) (2^H))
    rw [← mul_assoc] at p
    have := Nat.le_of_mul_le_mul_right (p.trans hs.phi) bp
    omega
  have many : ∀ j < f.K, 16 ≤ (univ.filter (fun x => f.e x = j)).card :=
    fun j hj => le_trans (by decide) (hf.low j hj.le)
  have total := L.remaining_mass hf hi hs.hdef count
  obtain ⟨Y, mass, cap, spent⟩ := Packing.top_boxes f.e L.P bp hp hf.cap budget
    many L.rich total large
  refine ⟨L.append n, L.append_good lo up big count, ?_, ?_⟩
  · exact L.append_block Y (fun a => (mass a).trans hs.hdef) cap spent
  · exact Nat.add_le_add L.size up.le

end PST
end

-- PST.Induction
section
/-! Exact transition between consecutive binary levels.
The field r stores unallocated squared norm divided by the box value squared. -/

namespace PST
open Finset

variable {d i j : ℕ} {f : Layer}

theorem start_history (hi : 2 ≤ i) (hf : Good d (i-1) f) :
    Nonempty (History d i f 0) := by
  refine ⟨{ b := fun _ => ⟨0, fun _ _ => 0⟩
            P := fun _ x => beta d i * f.w x
            r := Q d i
            count := by simp
            size := by simp
            parity := by simp
            cap := by simp
            col := by simp
            row := by simp [Batch.cost, Budget.spent]
            norm := by simp
            mass := ?_
            early := by simp
            late := by simp
            top := by simp
            eligible := by simp }⟩
  simp only [pow_zero, mul_one, mul_assoc (beta d i), ← sq, ← mul_sum, hf.norm]
  exact (Q_step d i (by omega)).symm

theorem cost_zero (b : ℕ → Batch f) (x : Fin f.n)
    (h : ∀ k < j, (b k).use x = 0) : Batch.cost b x j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Batch.cost b x j + (b j).use x * 2^j = 0
    rw [h j (by omega), ih (fun k hk => h k (by omega))]
    simp

/-- An odd count can only occur after a row was eligible. -/
theorem History.odd_bound (s : History d i f j) (hi : 2 ≤ i)
    (x : Fin f.n) (ho : s.P j x % 2 ≠ 0) : 8 * f.w x ≤ 4*i*2^j := by
  by_contra! h
  have hzero : Batch.cost s.b x j = 0 := by
    apply cost_zero
    intro k hk
    apply s.eligible k hk x
    have hh := Nat.mul_le_mul_left (4*i)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j by omega))
    rw [pow_succ, ← mul_assoc] at hh
    omega
  have hrow := s.row x
  rw [hzero, zero_add] at hrow
  have hw : 2^j ≤ f.w x := by
    have := Nat.mul_le_mul_right (2^j) (show 8 ≤ 4*i by omega)
    omega
  have hle := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp hw
  obtain ⟨k, hke⟩ := pow_dvd_pow 2 hle
  have eqw : f.w x = 2^j * k := hke
  rw [eqw, mul_left_comm, mul_comm (2^j)] at hrow
  have he := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) hrow
  rw [he, beta, mul_assoc] at ho
  omega


/-- Double counting the mass just spent proves the proposed number of
boxes fits, without assuming nonnegative residual mass in advance. -/
theorem carry_mass {a : Batch f} {s : History d i f j}
    (hi : 2 ≤ i) (ha : Request s a) (hp : ∀ x, a.use x ≤ s.P j x) :
    ∃ (p : Fin f.n → ℕ) (r : ℕ), (∀ x, s.P j x = a.use x + 2*p x) ∧
      s.r = a.n + 4*r ∧ (∑ x, p x * f.w x) = 4*i*2^(j+1)*r := by
  let p := fun x => (s.P j x - a.use x) / 2
  have hr (x) : s.P j x = a.use x + 2*p x := by
    have := hp x
    have := ha.odd x
    unfold p
    omega
  have hc : (∑ x, a.use x * f.w x) = a.n * (4*i*2^j) := by
    simp only [Batch.use, sum_mul]
    rw [sum_comm]
    simp [ha.col]
  have hm := s.mass
  conv_lhs at hm => arg 2; ext x; rw [hr x, add_mul, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, hc] at hm
  have hL : 0 < 4*i*2^j := by positivity
  have hn : a.n ≤ s.r := by
    apply Nat.le_of_mul_le_mul_left _ hL
    rw [mul_comm _ a.n, ← hm]
    omega
  have hcng : a.n % 4 = s.r % 4 := by
    rw [ha.number]
    exact (Budget.boxes_spec hL).2.1
  let r := (s.r - a.n)/4
  have he : s.r = a.n + 4*r := by unfold r; omega
  refine ⟨p, r, hr, he, ?_⟩
  rw [he] at hm
  rw [pow_succ]
  linarith only [hm]


theorem next_history {H : ℕ} (hi : 2 ≤ i) (hd : 2*i ≤ d) (hf : Good d (i-1) f)
    (hH : f.K < H) (hh : 128*(4*i*2^H) ≤ M d*2^f.K)
    (hp : 256*2^H ≤ beta d i*2^f.K)
    (hj : j < H) (s : History d i f j) : Nonempty (History d i f (j+1)) := by
  have par := s.odd_bound hi
  have ht := forced_bounds hi hd hf par
  have hL : 0 < 4*i*2^j := by positivity
  have hu := Budget.boxes_lt (residue := s.r) (by unfold M; omega) hL ht.1
  obtain ⟨a, ha⟩ := make_request hf hi hd hH hh hj s par hu ht.2
  obtain ⟨p, r, he, hr, hm⟩ := carry_mass hi ha (pay s ha hf hd hj hp)
  let b := Function.update s.b j a
  let P := Function.update s.P (j+1) p
  have bs (k) (hk : k < j) : b k = s.b k := Function.update_of_ne hk.ne _ _
  have ps (k) (hk : k ≤ j) : P k = s.P k := Function.update_of_ne (by omega) _ _
  have bj : b j = a := Function.update_self _ _ _
  have pj : P (j+1) = p := Function.update_self _ _ _
  have box := Budget.boxes_spec (T := forced f (s.P j)) (residue := s.r) hL
  rw [← ha.number] at box hu
  refine ⟨{ b := b, P := P, r := r, count := ?_, size := ?_, parity := ?_,
            cap := ?_, col := ?_, row := ?_, norm := ?_, mass := ?_,
            early := ?_, late := ?_, top := ?_, eligible := ?_ }⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.count k h
    · rw [bj]; exact ⟨box.1, hu⟩
  · intro k hk
    rw [ps k (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.size k h
    · rw [bj]; exact box.2.2.2
  · intro k hk
    rw [ps k (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact s.parity k h
    · exact par
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.cap k h
    · rw [bj]; exact ha.cap
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.col k h
    · rw [bj]; exact ha.col
  · intro x
    have eq : Batch.cost b x j = Batch.cost s.b x j := by
      rw [Batch.cost_sum, Batch.cost_sum]
      exact sum_congr rfl fun k hk => by rw [bs k (mem_range.mp hk)]
    change Batch.cost b x j + (b j).use x * 2^j + P (j+1) x * 2^(j+1) = _
    rw [eq, bj, pj, ← s.row x, he, pow_succ]
    ring
  · have eq : (∑ k ∈ range j, (b k).n * (2^k)^2) =
        ∑ k ∈ range j, (s.b k).n * (2^k)^2 :=
      sum_congr rfl fun k hk => by rw [bs k (mem_range.mp hk)]
    rw [sum_range_succ, eq, bj, ← s.norm, hr, pow_succ]
    ring
  · rw [pj]; exact hm
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.early k h
    · rw [bj]; exact ha.early
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.late k h
    · rw [bj]; exact ha.late
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.top k h
    · rw [bj]; exact ha.top
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · rw [bs k h]; exact s.eligible k h
    · rw [bj]; exact ha.eligible

/-- Iterate all stages strictly below the largest denomination. -/
theorem lower_extension : LowerExtension := by
  intro d i hi hd f hf H hH _ _ _ hh hp _
  have build (n : ℕ) (hn : n ≤ H) : Nonempty (History d i f n) := by
    induction n with
    | zero => exact start_history hi hf
    | succ n ih =>
      obtain ⟨s⟩ := ih (by omega)
      exact next_history hi hd hf hH hh hp (by omega) s
  obtain ⟨s⟩ := build H le_rfl
  exact flatten hi hd s

/-- Lemma 3.1, without any layer-existence hypothesis. -/
theorem extension : Extension := extension_of_lower lower_extension

end PST
end

-- PST.Product
section
/-!
# Cartesian products of Krawtchouk certificates

For graphs with a common scale the rank adds and the integer weights multiply.
This is the odd-distance extension of Section 4 of the quadratic manuscript.
-/

namespace PST

set_option backward.isDefEq.respectTransparency false

open SimpleGraph

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {G : SimpleGraph X} {H : SimpleGraph Y}
  [DecidableRel G.Adj] [DecidableRel H.Adj]
  {u v : X} {a b : Y} {d e t : ℕ}

instance boxDecidable [DecidableEq X] [DecidableEq Y] :
    DecidableRel (G □ H).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1))

private lemma cancelLeft (a b c : ℕ) : a + b + 1 = a + c ↔ b + 1 = c := by omega
private lemma cancelRight (a b c : ℕ) : a + b + 1 = c + b ↔ a + 1 = c := by omega

/-- The Cartesian product realizes the path at the sum of the two distances.
The vertex type is exactly the Cartesian product; the new certificate does not
add any further vertices. -/
def Certificate.boxProd [DecidableRel (G □ H).Adj] (C : Certificate G u v d t)
    (D : Certificate H a b e t) : Certificate (G □ H) (u, a) (v, b) (d+e) t where
  rank x := C.rank x.1 + D.rank x.2
  w x := C.w x.1 * D.w x.2
  tpos := C.tpos
  pos x := Nat.mul_pos (C.pos x.1) (D.pos x.2)
  bound x := Nat.add_le_add (C.bound x.1) (D.bound x.2)
  left := by
    rintro ⟨x, y⟩
    simp only [Nat.add_eq_zero_iff, C.left, D.left, Prod.mk.injEq]
  right := by
    rintro ⟨x, y⟩
    simp only [Prod.mk.injEq, ← C.right, ← D.right]
    have := C.bound x
    have := D.bound y
    omega
  ends := by rw [C.ends, D.ends]
  step := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [SimpleGraph.boxProd_adj] at h
    dsimp only
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · have := C.step _ _ h
      omega
    · have := D.step _ _ h
      omega
  lower := by
    rintro ⟨x, y⟩
    simp only [neighborFinset_boxProd, Finset.sum_disjUnion, Finset.sum_product, Finset.sum_singleton]
    simp only [cancelRight, cancelLeft, ← ite_zero_mul]
    rw [← Finset.sum_mul, C.lower]
    simp only [ite_zero_mul, ← mul_ite_zero, ← Finset.mul_sum, D.lower]
    ring
  upper := by
    rintro ⟨x, y⟩
    have sub : d + e - (C.rank x + D.rank y) = (d - C.rank x) + (e - D.rank y) := by
      have := C.bound x
      have := D.bound y
      omega
    simp only [neighborFinset_boxProd, Finset.sum_disjUnion, Finset.sum_product, Finset.sum_singleton]
    simp only [cancelRight, cancelLeft, ← ite_zero_mul]
    rw [← Finset.sum_mul, C.upper]
    simp only [ite_zero_mul, ← mul_ite_zero, ← Finset.mul_sum, D.upper, sub]
    ring

namespace Three

/-- Two stars whose leaves are joined by 3s copies of K_{4s,4s}. The
chosen scale 2s need not be fixed until the construction is used. -/
abbrev V (s : ℕ) := Bool × Option (Fin (3*s) × Fin (4*s))

variable {s : ℕ}

def edge : V s → V s → Prop
  | (_, none), (_, none) => False
  | (i, none), (j, some _) => i = j
  | (i, some _), (j, none) => i = j
  | (i, some x), (j, some y) => i ≠ j ∧ x.1 = y.1

def graph (s : ℕ) : SimpleGraph (V s) where
  Adj := edge
  symm := by
    constructor
    rintro ⟨i, _|x⟩ ⟨j, _|y⟩ <;> simp [edge, eq_comm]
  loopless := by
    constructor
    rintro ⟨i, _|x⟩ <;> simp [edge]

instance : DecidableRel (graph s).Adj := by
  rintro ⟨i, _|x⟩ ⟨j, _|y⟩ <;> simp only [graph, edge] <;> infer_instance

def rank : V s → ℕ
  | (false, none) => 0
  | (false, some _) => 1
  | (true, some _) => 2
  | (true, none) => 3

def w : V s → ℕ
  | (_, none) => 2*s
  | (_, some _) => 1

theorem order (s : ℕ) : Fintype.card (V s) = 6 * (2*s)^2 + 2 := by
  simp [V]
  ring

/-- The distance-three certificate at any positive even scale. -/
def cert (s : ℕ) (hs : 0 < s) :
    Certificate (graph s) (false, none) (true, none) 3 (2*s) where
  rank := rank
  w := w
  tpos := Nat.mul_pos (by decide) hs
  pos := by rintro ⟨i, _|x⟩ <;> simp [w, hs]
  bound := by rintro ⟨_|_, _|x⟩ <;> simp [rank]
  left := by rintro ⟨_|_, _|x⟩ <;> simp [rank]
  right := by rintro ⟨_|_, _|x⟩ <;> simp [rank]
  ends := rfl
  step := by
    rintro ⟨_|_, _|x⟩ ⟨_|_, _|y⟩ <;> simp [graph, edge, rank]
  lower := by
    rintro ⟨_|_, _|x⟩ <;>
      simp [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_option,
        graph, edge, rank, w] <;> ring
  upper := by
    rintro ⟨_|_, _|x⟩ <;>
      simp [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_option,
        graph, edge, rank, w] <;> ring

end Three

/-- Odd-distance extension with the exact scale of the quadratic paper. -/
def Certificate.addThree [DecidableEq X] (C : Certificate G u v d 4096) :
    Certificate (G □ Three.graph 2048) (u, (false, none)) (v, (true, none)) (d+3) 4096 :=
  C.boxProd (Three.cert 2048 (by decide))

/-- The cost of the odd extension is an absolute constant factor. -/
theorem addThree_card (X : Type*) [Fintype X] :
    Fintype.card (X × Three.V 2048) = Fintype.card X * (6 * 4096^2 + 2) := by
  rw [Fintype.card_prod, Three.order]

end PST
end

-- PST.Upper
section
/-!
# From the one-layer extension to the quadratic upper bound

Isolates the combinatorics of a single extension from all remaining steps:
iteration, reflection, assembly, replacement by simple edges, the odd case,
the distance and diameter calculation, and the exact matrix exponential.
-/

namespace PST

open SimpleGraph

/-- Iterate the one-step construction as far as any rank in the first half.
The uniform bound on the size is maintained throughout the induction. -/
theorem chain (h : Extension) {d k : ℕ} (hk : 1 ≤ k) (hkd : 2*k ≤ d) :
    ∃ f : ℕ → Layer, f 1 = leaves d ∧ Good d k (f k) ∧
      (∀ i, 1 ≤ i → i ≤ k → (f i).n ≤ 34*M d) ∧
      ∀ i, 2 ≤ i → i ≤ k → Block d i (f (i-1)) (f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      refine ⟨fun _ => leaves d, rfl, leaves_good (by omega), ?_, ?_⟩
      · intro i _ _
        change M d ≤ 34*M d
        omega
      · intro i hi hi'
        omega
    obtain ⟨f, h1, hf, hsize, hprev⟩ := ih (by omega) (by omega)
    obtain ⟨g, hg, hb, hn⟩ := h d (k+1) (by omega) hkd (f k) hf
    have ng : g.n ≤ 34*M d := by
      have hw := hg.height (by omega) hkd
      have np := hsize k (by omega) le_rfl
      unfold M at *
      omega
    refine ⟨fun i => if i = k+1 then g else f i, ?_, ?_, ?_, ?_⟩
    · simpa only [if_neg (show 1 ≠ k+1 by omega)] using h1
    · simpa using hg
    · intro i hi hik
      dsimp only
      split
      · exact ng
      · exact hsize _ hi (by omega)
    · intro i hi hik
      dsimp only
      rw [if_neg (show i-1 ≠ k+1 by omega)]
      split
      · rename_i hix
        subst i
        exact hb
      · exact hprev i hi (by omega)

/-- Reflection shares the central layer rather than doubling it. -/
theorem evenWeighted (h : Extension) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (A : V → V → ℕ) (u v : V),
      (∃ C : WeightedCertificate A u v (2*m) 512, Width C.rank (34*M (2*m))) ∧
      Fintype.card V ≤ (2*m+1)*(34*M (2*m)) := by
  obtain ⟨f, h1, _, hw, hb⟩ := chain h hm (le_refl (2*m))
  let a : ℕ → Slice := fun i => if i = 0 then pole m else scaled m i (f i)
  have links : ∀ i, 1 ≤ i → i ≤ m → Link (2*m) i (a (i-1)) (a i) := by
    intro i hi him
    unfold a
    by_cases he : i = 1
    · subst i
      simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, h1]
      exact link_star m
    · rw [if_neg (show i - 1 ≠ 0 by omega), if_neg (show i ≠ 0 by omega)]
      exact link_block (by omega) him (hb i (by omega) him)
  apply assemble (m := m) (by omega) (mirror m a) _ _ (mirror_links links)
  · intro i hi
    let j := min i (2*m-i)
    change (a j).n ≤ _
    unfold a
    split
    · change 1 ≤ 34 * M (2*m)
      unfold M
      omega
    · have hj : j ≤ m := by unfold j; omega
      exact hw j (by omega) hj
  · simp [mirror, a]
  · simp [mirror, a]

/-- Uniform constants. The second accounts for taking a product with a
fixed graph at distance three. No dependence on the requested d remains. -/
def evenCost : ℕ := 64 * 2 * 34 * 262144

def cost : ℕ := evenCost * (6 * 4096^2 + 2)

/-- Existence of the finite, integral certificate. -/
def CertifiedOrder (d n width : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v : V), Fintype.card V ≤ n ∧ ∃ C : Certificate G u v d 4096, Width C.rank width

theorem evenCertificate (h : Extension) {m : ℕ} (hm : 1 ≤ m) :
    CertifiedOrder (2*m) (evenCost * (2*m)^2) (evenCost*(2*m)) := by
  obtain ⟨V, _, A, u, v, ⟨C, hw⟩, hV⟩ := evenWeighted h hm
  obtain ⟨X, _, G, _, x, y, ⟨D, hwD⟩, hX⟩ := C.realize hw
  refine ⟨X, inferInstance, G, inferInstance, x, y, ?_, ⟨D, hwD.mono (by unfold M evenCost; omega)⟩⟩
  calc
    _ ≤ 64 * ((2*m+1) * (34 * M (2*m))) := hX.trans (Nat.mul_le_mul_left 64 hV)
    _ ≤ 64 * ((2*(2*m)) * (34 * M (2*m))) :=
      Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold evenCost M; ring

/-- Uniform quadratic order at scale 4096, including both parities. -/
theorem upper_certificate (h : Extension) (d : ℕ) (hd : 2 ≤ d) :
    CertifiedOrder d (cost * d^2) (cost*d) := by
  classical
  by_cases he : d % 2 = 0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ d = 2*m := ⟨d/2, by omega, by omega⟩
    obtain ⟨V, _, G, _, u, v, hw, ⟨C, hwC⟩⟩ := evenCertificate h hm
    exact ⟨V, inferInstance, G, inferInstance, u, v,
      hw.trans (Nat.mul_le_mul_right _ (by decide : evenCost ≤ cost)), ⟨C, hwC.mono (Nat.mul_le_mul_right _ (by decide : evenCost ≤ cost))⟩⟩
  by_cases ht : d = 3
  · subst d
    refine ⟨Three.V 2048, inferInstance, Three.graph 2048, inferInstance, (false, none),
      (true, none), ?_, ⟨Three.cert 2048 (by decide), (Width.trivial _).mono (by rw [Three.order]; decide)⟩⟩
    rw [Three.order]
    decide
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ d = 2*m+3 := ⟨(d-3)/2, by omega, by omega⟩
  obtain ⟨V, _, G, _, u, v, hw, ⟨C, hwC⟩⟩ := evenCertificate h hm
  refine ⟨V × Three.V 2048, inferInstance, G □ Three.graph 2048, inferInstance,
    (u, (false, none)), (v, (true, none)), ?_, ⟨C.addThree, ?_⟩⟩
  rw [addThree_card]
  unfold cost
  rw [Nat.mul_right_comm evenCost (6*4096^2+2) ((2*m+3)^2)]
  exact Nat.mul_le_mul_right _
    (hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

  refine (hwC.product (Three.cert 2048 (by decide)).rank).mono ?_
  rw [Three.order]
  unfold cost
  rw [Nat.mul_right_comm evenCost (2*m)]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ 3)

/-- Once the single-layer extension is supplied, the conclusion holds for
every distance d ≥ 2 at the same time, with the exact transfer phase. -/
theorem upper (h : Extension) :
    ∃ C : ℕ, ∀ d : ℕ, 2 ≤ d →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
        Fintype.card V ≤ C*d^2 ∧ G.Connected ∧ G.IsBipartite ∧ G.diam = d ∧
        G.dist u v = d ∧ Nonempty (Certificate G u v d 4096) ∧
        (NormedSpace.exp (((-Complex.I) * ((Real.pi / 8192 : ℝ) : ℂ)) •
          G.adjMatrix ℂ)).mulVec (Pi.single u 1) = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  classical
  refine ⟨cost, ?_⟩
  intro d hd
  obtain ⟨V, _, G, _, u, v, hv, ⟨C, _⟩⟩ := upper_certificate h d hd
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hv, C.connected,
    C.bipartite, C.diameter, C.distance, ⟨C⟩, ?_⟩
  have eq : 2 * ((4096 : ℕ) : ℝ) = 8192 := by norm_num
  simpa only [eq] using C.transfer

end PST
end

-- PST.Speed
section
/-!
# The universal time-dependent speed bound

For each distance cut, differentiate the probability outside the cut.
Currents internal to a set cancel in pairs. Cauchy–Schwarz on the oriented
edges of a cut controls its current by the masses of the two boundary layers.
The proof does not assume a quotient, connectedness or a spectral theorem.
-/
noncomputable section
namespace PST.Speed

open Finset
open scoped Matrix Matrix.Norms.Operator ComplexConjugate

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)

/-- The column of the adjacency evolution starting at vertex u. -/
def walk [DecidableEq V] (s : ℝ) : V → ℂ :=
  NormedSpace.exp (((-Complex.I) * (s : ℂ)) • G.adjMatrix ℂ) *ᵥ Pi.single u 1

theorem walk_zero [DecidableEq V] : walk G u 0 = Pi.single u 1 := by
  simp only [walk, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

theorem walk_deriv [DecidableEq V] (s : ℝ) (x : V) :
    HasDerivAt (fun b => walk G u b x)
      ((-Complex.I) * ∑ y ∈ G.neighborFinset x, walk G u s y) s := by
  let A := (-Complex.I) • G.adjMatrix ℂ
  let f := fun b : ℂ => NormedSpace.exp (b • A) *ᵥ Pi.single u (1 : ℂ)
  have h (z : ℂ) : HasDerivAt (fun b => f b x) ((A *ᵥ f z) x) z := by
    let L : Matrix V V ℂ →L[ℂ] ℂ :=
      ⟨Matrix.entryLinearMap ℂ ℂ x u, continuous_id.matrix_elem x u⟩
    unfold f
    simp_rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    exact L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const' A z)
  have hw (b : ℝ) : f b = walk G u b := by
    unfold f A walk
    rw [smul_smul, mul_comm _ (-Complex.I)]
  have hh := (h s).comp_ofReal (z := s)
  simp_rw [hw, A, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_mulVec_apply] at hh
  exact hh

/-- Probability current from y to x, extended by zero on nonedges. -/
def current (z : V → ℂ) (x y : V) : ℝ :=
  if G.Adj x y then 2 * (z y * conj (z x)).im else 0

omit [Fintype V] in
theorem current_swap (z : V → ℂ) (x y : V) :
    current G z x y = - current G z y x := by
  by_cases h : G.Adj x y
  · simp only [current, if_pos h, if_pos h.symm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp [current, h, mt SimpleGraph.Adj.symm h]

omit [Fintype V] in
theorem current_le (z : V → ℂ) (x y : V) :
    current G z x y ≤ 2 * (‖z x‖ * ‖z y‖) := by
  unfold current
  split
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa [norm_mul, mul_comm] using Complex.im_le_norm (z y * conj (z x))
  · positivity

theorem coordinate_deriv [DecidableEq V] (s : ℝ) (x : V) :
    HasDerivAt (fun b => ‖walk G u b x‖ ^ 2)
      (∑ y, current G (walk G u s) x y) s := by
  have h := walk_deriv G u s x
  have hr : HasDerivAt (fun b => (walk G u b x).re)
      ((-Complex.I) * ∑ y ∈ G.neighborFinset x, walk G u s y).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have hi : HasDerivAt (fun b => (walk G u b x).im)
      ((-Complex.I) * ∑ y ∈ G.neighborFinset x, walk G u s y).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
  simp only [Complex.sq_norm, Complex.normSq_apply]
  convert! (hr.fun_mul hr).add (hi.fun_mul hi) using 1
  simp only [current, ← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, ← Finset.mul_sum,
    ← Complex.im_sum, ← Finset.sum_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

omit [Fintype V] in
/-- Internal currents cancel for any finite set, including the full vertex set. -/
theorem internal_zero (z : V → ℂ) (S : Finset V) :
    ∑ x ∈ S, ∑ y ∈ S, current G z x y = 0 := by
  have h : (∑ x ∈ S, ∑ y ∈ S, current G z x y) =
      -(∑ x ∈ S, ∑ y ∈ S, current G z x y) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun x _ => current_swap G z x y
  linarith

def mass (S : Finset V) (z : V → ℂ) : ℝ := ∑ x ∈ S, ‖z x‖ ^ 2

omit [Fintype V] in
lemma mass_nonneg (S : Finset V) (z : V → ℂ) : 0 ≤ mass S z :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype V] in
lemma mass_single [DecidableEq V] (S : Finset V) (v : V) (a : ℂ) :
    mass S (a • (Pi.single v 1 : V → ℂ)) = if v ∈ S then ‖a‖ ^ 2 else 0 := by
  unfold mass
  by_cases hv : v ∈ S
  · rw [sum_eq_single_of_mem v hv, if_pos hv]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
  · rw [if_neg hv]
    apply sum_eq_zero
    intro x hx
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    simp [Pi.single_eq_of_ne hne]

theorem mass_total [DecidableEq V] (s : ℝ) : mass univ (walk G u s) = 1 := by
  have h (b : ℝ) : HasDerivAt (fun a => mass univ (walk G u a)) 0 b := by
    have h' := HasDerivAt.fun_sum (u := univ) fun (x : V) _ => coordinate_deriv G u b x
    rw [internal_zero] at h'
    exact h'
  have hh := is_const_of_deriv_eq_zero (f := fun a => mass univ (walk G u a))
    (fun b => (h b).differentiableAt) (fun b => (h b).deriv) s 0
  rw [hh, walk_zero]
  simpa using mass_single (univ : Finset V) u 1

/-- Vertices of a fixed rank and vertices strictly beyond a cut. -/
def layer (i : ℕ) : Finset V := univ.filter (fun x => G.dist u x = i)
def outer (i : ℕ) : Finset V := univ.filter (fun x => i < G.dist u x)

/-- Each crossing edge is oriented from the higher endpoint to the lower. -/
def cut (i : ℕ) : Finset (V × V) :=
  ((layer G u (i+1)) ×ˢ (layer G u i)).filter (fun p => G.Adj p.1 p.2)

omit [DecidableRel G.Adj] in
@[simp] lemma mem_layer (i : ℕ) (x : V) : x ∈ layer G u i ↔ G.dist u x = i := by
  simp [layer]

omit [DecidableRel G.Adj] in
@[simp] lemma mem_outer (i : ℕ) (x : V) : x ∈ outer G u i ↔ i < G.dist u x := by
  simp [outer]

@[simp] lemma mem_cut (i : ℕ) (p : V × V) :
    p ∈ cut G u i ↔ (G.dist u p.1 = i + 1 ∧ G.dist u p.2 = i) ∧ G.Adj p.1 p.2 := by
  simp [cut]

omit [Fintype V] [DecidableRel G.Adj] in
lemma dist_step {x y : V} (h : G.Adj x y) : G.dist u x ≤ G.dist u y + 1 := by
  by_cases hr : G.Reachable u y
  · obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
    simpa [hw] using SimpleGraph.dist_le (w.concat h.symm)
  · have hx : ¬G.Reachable u x := fun r => hr (r.trans h.reachable)
    simp [SimpleGraph.dist_eq_zero_of_not_reachable hx]

theorem cut_deriv [DecidableEq V] (i : ℕ) (s : ℝ) :
    HasDerivAt (fun b => mass (outer G u i) (walk G u b))
      (∑ p ∈ cut G u i, current G (walk G u s) p.1 p.2) s := by
  let S := outer G u i
  let T := univ.filter (fun y => ¬ i < G.dist u y)
  let J := current G (walk G u s)
  have h := HasDerivAt.fun_sum (u := S) fun (x : V) _ => coordinate_deriv G u s x
  have he : (∑ x ∈ S, ∑ y, J x y) = (∑ p ∈ cut G u i, J p.1 p.2) := by
    have hp (x : V) : (∑ y, J x y) = (∑ y ∈ S, J x y) + ∑ y ∈ T, J x y :=
      (sum_filter_add_sum_filter_not univ (fun y => i < G.dist u y) (J x)).symm
    simp_rw [hp]
    rw [Finset.sum_add_distrib, show (∑ x ∈ S, ∑ y ∈ S, J x y) = 0 from
      internal_zero G (walk G u s) S, zero_add, ← Finset.sum_product']
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨⟨hx, hy⟩, _⟩ := (mem_cut G u i p).mp hp
      simp [S, T, hx, hy]
    · intro p hp hn
      simp only [S, T, mem_product, mem_outer, mem_filter, mem_univ, true_and] at hp
      have hna : ¬ G.Adj p.1 p.2 := by
        intro ha
        have hs := dist_step G u ha
        exact hn ((mem_cut G u i p).mpr ⟨⟨by omega, by omega⟩, ha⟩)
      simp [J, current, hna]
  exact he ▸ h

/-- Cauchy–Schwarz on the cut, then enlargement to the whole pair of layers. -/
theorem cut_le (i : ℕ) (z : V → ℂ) :
    (∑ p ∈ cut G u i, current G z p.1 p.2) ≤
      Real.sqrt (cut G u i).card *
        (mass (layer G u (i+1)) z + mass (layer G u i) z) := by
  let E := cut G u i
  let S := layer G u (i+1)
  let T := layer G u i
  let f := fun p : V × V => ‖z p.1‖ * ‖z p.2‖
  have hsq : (∑ p ∈ E, f p ^ 2) ≤ mass S z * mass T z := by
    have hsub : E ⊆ S ×ˢ T := Finset.filter_subset _ _
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p => f p ^ 2) (fun _ _ _ => sq_nonneg _))
    simp only [Finset.sum_product, f, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, mass, le_refl]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt E (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  simp only [mul_one] at hcs
  have hroot : Real.sqrt (∑ p ∈ E, f p ^ 2) ≤ (mass S z + mass T z) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact div_nonneg (add_nonneg (mass_nonneg S z) (mass_nonneg T z)) (by norm_num)
    · nlinarith [sq_nonneg (mass S z - mass T z)]
  calc
    _ ≤ ∑ p ∈ E, 2 * f p := sum_le_sum fun p _ => current_le G z p.1 p.2
    _ = 2 * ∑ p ∈ E, f p := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.sqrt E.card * ((mass S z + mass T z) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hcs.trans (mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _))
    _ = _ := by change _ = Real.sqrt E.card * (mass S z + mass T z); ring

omit [DecidableRel G.Adj] in
lemma disjoint_layers (d k : ℕ) :
    Set.PairwiseDisjoint (↑(range d) : Set ℕ) (fun i => layer G u (i+k)) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  rw [mem_layer] at hx hy
  omega

omit [DecidableRel G.Adj] in
lemma layer_mass_sum [DecidableEq V] (d k : ℕ) (z : V → ℂ) :
    ∑ i ∈ range d, mass (layer G u (i+k)) z ≤ mass univ z := by
  unfold mass
  rw [← Finset.sum_biUnion (disjoint_layers G u d k)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

variable [DecidableEq V] (v : V) {τ : ℝ} {γ : ℂ}
    (hγ : ‖γ‖ = 1) (h : walk G u τ = γ • (Pi.single v 1 : V → ℂ))

lemma init_outer (i : ℕ) : mass (outer G u i) (walk G u 0) = 0 := by
  rw [walk_zero]
  simpa [SimpleGraph.dist_self] using mass_single (outer G u i) u 1

include hγ h in
lemma end_outer (i : ℕ) (hi : i < G.dist u v) :
    mass (outer G u i) (walk G u τ) = 1 := by
  rw [h, mass_single, if_pos ((mem_outer G u i v).mpr hi), hγ, one_pow]

include hγ h in
lemma cut_pos (i : ℕ) (hi : i < G.dist u v) : 0 < (cut G u i).card := by
  by_contra! hcard
  have hc : cut G u i = ∅ := card_eq_zero.mp (by omega)
  have hder (s : ℝ) : HasDerivAt (fun b => mass (outer G u i) (walk G u b)) 0 s := by
    simpa only [hc, sum_empty] using cut_deriv G u i s
  have hh := is_const_of_deriv_eq_zero (f := fun b => mass (outer G u i) (walk G u b))
    (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) 0 τ
  rw [init_outer, end_outer G u v hγ h i hi] at hh
  exact zero_ne_one hh

include hγ h in
/-- Weighted distance cut estimate, valid for the first transfer and any later transfer. -/
theorem speed (ht : 0 < τ) :
    ∑ i ∈ range (G.dist u v), 1 / Real.sqrt (cut G u i).card ≤ 2 * τ := by
  let d := G.dist u v
  let F := fun s : ℝ =>
    ∑ i ∈ range d, mass (outer G u i) (walk G u s) / Real.sqrt (cut G u i).card
  have hder (s : ℝ) : HasDerivAt F
      (∑ i ∈ range d, (∑ p ∈ cut G u i, current G (walk G u s) p.1 p.2) /
        Real.sqrt (cut G u i).card) s :=
    HasDerivAt.fun_sum fun i _ => (cut_deriv G u i s).div_const _
  have hle (s : ℝ) : deriv F s ≤ 2 := by
    rw [(hder s).deriv]
    calc
      _ ≤ ∑ i ∈ range d, (mass (layer G u (i+1)) (walk G u s) +
          mass (layer G u i) (walk G u s)) := by
        apply sum_le_sum
        intro i hi
        have hp := cut_pos G u v hγ h i (mem_range.mp hi)
        exact (div_le_iff₀' (by positivity)).mpr (cut_le G u i _)
      _ ≤ 2 := by
        rw [sum_add_distrib]
        have h1 := layer_mass_sum G u d 1 (walk G u s)
        have h0 := layer_mass_sum G u d 0 (walk G u s)
        rw [mass_total] at h0 h1
        exact (add_le_add h1 h0).trans (by norm_num)
  have hmv := image_sub_le_mul_sub_of_deriv_le (f := F)
    (fun s => (hder s).differentiableAt) hle ht.le
  have h0 : F 0 = 0 := by simp [F, init_outer]
  rw [h0, sub_zero, sub_zero] at hmv
  refine le_trans (le_of_eq ?_) hmv
  exact sum_congr rfl fun i hi => by rw [end_outer G u v hγ h i (mem_range.mp hi)]


include hγ h in
/-- The sum of geometric widths of consecutive layers bounds the distance. -/
theorem distance_sq (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 ≤ 2 * τ *
      ∑ i ∈ range (G.dist u v), Real.sqrt (cut G u i).card := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (G.dist u v))
      (r := fun _ => (1 : ℝ)) (f := fun i => 1 / Real.sqrt (cut G u i).card)
      (g := fun i => Real.sqrt (cut G u i).card)
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun i hi => by
        have hp := cut_pos G u v hγ h i (mem_range.mp hi)
        rw [one_pow, div_mul_cancel₀ _ (by positivity)])
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_range] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (speed G u v hγ h ht)
    (sum_nonneg fun _ _ => Real.sqrt_nonneg _))

omit [DecidableRel G.Adj] in
lemma layer_card_sum (d k : ℕ) :
    ∑ i ∈ range d, (↑(layer G u (i+k)).card : ℝ) ≤ Fintype.card V := by
  rw [← Nat.cast_sum, ← Finset.card_biUnion (disjoint_layers G u d k)]
  exact_mod_cast Finset.card_le_univ _

lemma width_le_card (d : ℕ) :
    ∑ i ∈ range d, Real.sqrt (cut G u i).card ≤ Fintype.card V := by
  calc
    _ ≤ ∑ i ∈ range d, ((↑(layer G u (i+1)).card : ℝ) + (layer G u i).card) / 2 := by
      refine sum_le_sum ?_
      intro i _
      have hs : (cut G u i).card ≤ (layer G u (i+1)).card * (layer G u i).card :=
        (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
      have hs' : (↑(cut G u i).card : ℝ) ≤
          (↑(layer G u (i+1)).card : ℝ) * (layer G u i).card := by exact_mod_cast hs
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg ((↑(layer G u (i+1)).card : ℝ) - (layer G u i).card)]⟩
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      have h0 := layer_card_sum G u d 0
      simp only [Nat.add_zero] at h0
      linarith [layer_card_sum G u d 1]

/-- Orienting crossing edges from higher to lower rank makes them inject into the edge set. -/
lemma cuts_card_le (d : ℕ) :
    ∑ i ∈ range d, (cut G u i).card ≤ G.edgeFinset.card := by
  have hd : Set.PairwiseDisjoint (↑(range d) : Set ℕ) (cut G u) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact hij (((mem_cut G u i p).mp hp).1.2.symm.trans ((mem_cut G u j p).mp hq).1.2)
  rw [← card_biUnion hd]
  apply Finset.card_le_card_of_injOn (fun p : V × V => s(p.1, p.2))
  · intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact SimpleGraph.mem_edgeFinset.mpr ((mem_cut G u i p).mp hi).2
  · intro p hp q hq heq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hq
    obtain ⟨⟨h₁, h₂⟩, _⟩ := (mem_cut G u i p).mp hi
    obtain ⟨⟨h₃, h₄⟩, _⟩ := (mem_cut G u j q).mp hj
    rcases Sym2.eq_iff.mp heq with h' | ⟨h₅, h₆⟩
    · exact Prod.ext h'.1 h'.2
    · rw [h₅] at h₁
      rw [h₆] at h₂
      omega

lemma width_sq_le_edges (d : ℕ) :
    (∑ i ∈ range d, Real.sqrt (cut G u i).card)^2 ≤ (d : ℝ) * G.edgeFinset.card := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range d)
    (r := fun i => Real.sqrt (cut G u i).card)
    (f := fun _ => (1 : ℝ)) (g := fun i => (↑(cut G u i).card : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => by positivity)
    (fun _ _ => by rw [one_mul, Real.sq_sqrt (by positivity)])
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_range] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast cuts_card_le G u d)
    (by positivity))

include hγ h in
/-- Both order and size inequalities for any simple graph admitting transfer. -/
theorem bounds (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 / (2 * τ) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (4 * τ^2) ≤ G.edgeFinset.card := by
  have hd := distance_sq G u v hγ h ht
  constructor
  · exact (div_le_iff₀' (by positivity)).mpr
      (hd.trans (mul_le_mul_of_nonneg_left (width_le_card G u (G.dist u v)) (by positivity)))
  · by_cases hzero : G.dist u v = 0
    · simp [hzero]
    have hp : 0 < (G.dist u v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hd 2
    rw [mul_pow] at hsq
    have hbound := hsq.trans (mul_le_mul_of_nonneg_left
      (width_sq_le_edges G u (G.dist u v)) (sq_nonneg _))
    apply (div_le_iff₀' (by positivity)).mpr
    apply le_of_mul_le_mul_left _ hp
    convert! hbound using 1 <;> ring

end PST.Speed
end
end

-- PST.Quadratic
section
/-!
# The quadratic construction

The statements in this file have no layer-extension or arithmetic hypotheses.
The vertex type is in Type, and the graph is a Mathlib SimpleGraph.
-/

namespace PST

/-- A positive time and some phase of norm one, for the adjacency walk. -/
def Transfers {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (τ : ℝ) : Prop :=
  0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ Speed.walk G u τ = γ • (Pi.single v 1 : V → ℂ)

/-- The vertex and edge lower bounds for an arbitrary specified transfer time. -/
theorem Transfers.bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {τ : ℝ}
    (h : Transfers G u v τ) :
    (G.dist u v : ℝ)^2 / (2*τ) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (4*τ^2) ≤ G.edgeFinset.card := by
  obtain ⟨hp, γ, hγ, he⟩ := h
  exact Speed.bounds G u v hγ he hp

/-- For every d ≥ 2 the same absolute constants and the same transfer
time work. The equation uses the actual adjacency matrix of the simple graph.
The Certificate conjunct also gives a positive weighted path reduction. -/
theorem quadratic (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
      Fintype.card V ≤ cost * d^2 ∧
      2 * G.edgeFinset.card ≤ cost * 4096 * d^3 ∧
      G.Connected ∧ G.IsBipartite ∧ G.diam = d ∧ G.dist u v = d ∧
      Nonempty (Certificate G u v d 4096) ∧
      (∀ k : ℕ, (Finset.univ.filter (fun x => G.dist u x = k)).card ≤ cost*d) ∧
      Transfers G u v (Real.pi / 8192) ∧
      (NormedSpace.exp (((-Complex.I) * ((Real.pi / 8192 : ℝ) : ℂ)) •
        G.adjMatrix ℂ)).mulVec (Pi.single u 1) = (-Complex.I)^d • (Pi.single v 1 : V → ℂ) := by
  classical
  obtain ⟨V, _, G, _, u, v, hV, ⟨C, hw⟩⟩ := upper_certificate extension d hd
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hV, C.cubic hV,
    C.connected, C.bipartite, C.diameter, C.distance, ⟨C⟩, ?_, ?_, ?_⟩
  · intro k
    simpa only [C.distLeft] using hw.card k
  · refine ⟨by positivity, (-Complex.I)^d, by simp, ?_⟩
    simpa only [Speed.walk, show 2 * ((4096 : ℕ) : ℝ) = 8192 by norm_num] using C.transfer
  · simpa only [show 2 * ((4096 : ℕ) : ℝ) = 8192 by norm_num] using C.transfer

end PST
end

-- PST.Hankel
section
/-!
# Recovering unweighted powers from positive rational moments

For distinct support points r and positive weights w, the k-shifted Hankel
matrix H(k) has entries at (i,j) given by moment i+j+k. Thus
H(k) = Vᵀ D(w) D(r^k) V, where V is the invertible Vandermonde matrix.
The trace of H(0)⁻¹ H(k) is the unweighted sum of kth powers of the r's.
Everything to the left of this identity is rational.
-/

namespace PST
namespace Hankel

open Matrix

variable {n : ℕ}

private theorem trace_equiv (A B : Matrix (Fin n) (Fin n) ℚ)
    (L R : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0) (s : Fin n → ℝ)
    (ha : (Rat.castHom ℝ).mapMatrix A = L * R)
    (hb : (Rat.castHom ℝ).mapMatrix B = L * diagonal s * R) :
    (∑ i, s i) = ((A⁻¹ * B).trace : ℚ) := by
  have nz : A.det ≠ 0 := by
    intro h
    have ht := RingHom.map_det (Rat.castHom ℝ) A
    rw [ha, det_mul, h, map_zero] at ht
    exact (mul_ne_zero hL hR) ht.symm
  let X := (Rat.castHom ℝ).mapMatrix (A⁻¹ * B)
  have eq : L * (R * X) = L * (diagonal s * R) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ha, ← hb]
    exact (map_mul (Rat.castHom ℝ).mapMatrix A (A⁻¹ * B)).symm.trans
      (congrArg _ (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr nz)))
  have leq : R * X = diagonal s * R := by
    have h := congrArg (fun Y => L⁻¹ * Y) eq
    simpa only [nonsing_inv_mul_cancel_left L _ (isUnit_iff_ne_zero.mpr hL)] using h
  have req : diagonal s = R * X * R⁻¹ := by
    rw [leq, mul_nonsing_inv_cancel_right R _ (isUnit_iff_ne_zero.mpr hR)]
  calc
    _ = (diagonal s).trace := (trace_diagonal _).symm
    _ = X.trace := by
      rw [req, trace_mul_cycle, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR), one_mul]
    _ = _ := (AddMonoidHom.map_trace (Rat.castHom ℝ) (A⁻¹ * B)).symm

private theorem fin_power_rat (r w : Fin n → ℝ) (hr : Function.Injective r)
    (hpos : ∀ i, 0 < w i)
    (hm : ∀ k : ℕ, ∃ q : ℚ, (∑ i, w i * r i ^ k) = (q : ℝ))
    (k : ℕ) : ∃ q : ℚ, (∑ i, r i ^ k) = (q : ℝ) := by
  choose q hq using hm
  let H (k : ℕ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => q (i.val+j.val+k)
  let V := vandermonde r
  let L := Vᵀ * diagonal w
  have hv : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hr
  have hl : L.det ≠ 0 := by
    unfold L
    rw [det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero hv (Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne')
  have hankel (k : ℕ) : (Rat.castHom ℝ).mapMatrix (H k) =
      L * diagonal (fun i => r i ^ k) * V := by
    ext i j
    change (q (i.val+j.val+k) : ℝ) = _
    rw [← hq, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    unfold L
    rw [mul_diagonal, mul_diagonal, transpose_apply]
    simp only [V, vandermonde_apply, pow_add]
    ring
  have h0 : (Rat.castHom ℝ).mapMatrix (H 0) = L * V := by
    rw [hankel]
    simp [diagonal_one]
  exact ⟨_, trace_equiv (H 0) (H k) L V hl hv _ h0 (hankel k)⟩

theorem power_rat {S : Finset ℝ} (w : ℝ → ℝ) (hpos : ∀ r ∈ S, 0 < w r)
    (h : ∀ k : ℕ, ∃ q : ℚ, (∑ r ∈ S, w r * r^k) = (q : ℝ))
    (k : ℕ) : ∃ q : ℚ, (∑ r ∈ S, r^k) = (q : ℝ) := by
  let e := (Fintype.equivFin S).symm
  let r (i : Fin (Fintype.card S)) : ℝ := (e i).val
  have hr : Function.Injective r := Subtype.val_injective.comp e.injective
  have reindex (f : ℝ → ℝ) : (∑ i, f (r i)) = ∑ x ∈ S, f x :=
    (Fintype.sum_equiv e _ (fun x => f x.val) (fun _ => rfl)).trans (Finset.sum_coe_sort S f)
  have hm (l : ℕ) : ∃ q : ℚ, (∑ i, w (r i) * r i ^ l) = (q : ℝ) := by
    rw [reindex (fun x => w x * x ^ l)]
    exact h l
  rw [← reindex (fun x => x ^ k)]
  exact fin_power_rat r (fun i => w (r i)) hr (fun i => hpos _ (e i).property) hm k

end Hankel

/-- On a finite support with positive weights and rational moments, the sum
of squared differences of all ordered pairs is rational. -/
theorem moment_rational {S : Finset ℝ} (w : ℝ → ℝ) (hpos : ∀ r ∈ S, 0 < w r)
    (h : ∀ k : ℕ, ∃ q : ℚ, (∑ r ∈ S, w r * r^k) = (q : ℝ)) :
    ∃ q : ℚ, (∑ x ∈ S, ∑ y ∈ S, (x-y)^2) = (q : ℝ) := by
  obtain ⟨a, ha⟩ := Hankel.power_rat w hpos h 1
  obtain ⟨b, hb⟩ := Hankel.power_rat w hpos h 2
  simp only [pow_one] at ha
  refine ⟨2 * S.card * b - 2 * a^2, ?_⟩
  push_cast
  have sub (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2*x*y := by ring
  have inner (x : ℝ) : (∑ y ∈ S, 2 * x * y) = 2*x*a := by
    exact (Finset.mul_sum S (fun y : ℝ => y) (2*x)).symm.trans (congrArg (2*x*·) ha)
  have outer : (∑ x ∈ S, 2*x*(a:ℝ)) = 2*a*(a:ℝ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ha]
  simp only [sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, inner, outer, hb]
  ring

end PST
end

-- PST.Spectral
section
/-!
# The supported eigenvalues and their phases

A real orthogonal diagonalization gives scalar transfer equations over ℂ.
The spectral support is the set of *distinct* eigenvalues with nonzero
coefficient at the source. The return moments are rational because they
count walks. This supplies the input to the Hankel trace argument.
-/
noncomputable section
namespace PST.Spectral

open Finset
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem hermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix

def θ : V → ℝ := (hermitian G).eigenvalues
def U : Matrix V V ℝ := (hermitian G).eigenvectorUnitary
def R : Matrix V V ℝ := star (U G)

@[simp] theorem UR : U G * R G = 1 :=
  Unitary.coe_mul_star_self (hermitian G).eigenvectorUnitary

@[simp] theorem RU : R G * U G = 1 :=
  Unitary.coe_star_mul_self (hermitian G).eigenvectorUnitary

theorem spectral : G.adjMatrix ℝ = U G * Matrix.diagonal (θ G) * R G :=
  (hermitian G).spectral_theorem

theorem spectral_pow (k : ℕ) :
    (G.adjMatrix ℝ)^k = U G * Matrix.diagonal ((θ G) ^ k) * R G := by
  rw [← Matrix.diagonal_pow]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, spectral, pow_succ]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R G) (U G), RU, Matrix.one_mul]

omit [Fintype V] [DecidableEq V] in
theorem map_adj {K L : Type*} [Semiring K] [Semiring L] (φ : K →+* L) :
    (G.adjMatrix K).map φ = G.adjMatrix L := by
  ext i j
  simp [SimpleGraph.adjMatrix_apply, apply_ite φ]

theorem integral (j : V) : IsIntegral ℤ (θ G j) := by
  refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, map_adj]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp
    ((hermitian G).eigenvalues_mem_spectrum_real j)

theorem moment (u : V) (k : ℕ) :
    ∃ q : ℚ, (∑ j, R G j u ^ 2 * θ G j ^ k) = (q : ℝ) := by
  refine ⟨((G.adjMatrix ℚ)^k) u u, ?_⟩
  have hr : (Rat.castHom ℝ).mapMatrix (G.adjMatrix ℚ) = G.adjMatrix ℝ :=
    map_adj G (Rat.castHom ℝ)
  change _ = (Rat.castHom ℝ).mapMatrix ((G.adjMatrix ℚ)^k) u u
  rw [map_pow, hr, spectral_pow, Matrix.mul_apply]
  refine sum_congr rfl ?_
  intro j _
  rw [Matrix.mul_diagonal, Pi.pow_apply, R, Matrix.star_apply, star_trivial]
  ring

variable (u : V)

/-- The support records distinct eigenvalues, deleting the zero coefficients. -/
def support : Finset ℝ := (univ.filter fun j => R G j u ≠ 0).image (θ G)

def weight (r : ℝ) : ℝ := ∑ j ∈ univ.filter (fun j => R G j u ≠ 0) with θ G j = r,
  R G j u ^ 2

theorem mem_support (r : ℝ) :
    r ∈ support G u ↔ ∃ j, R G j u ≠ 0 ∧ θ G j = r := by
  simp [support]

theorem support_integral (r : ℝ) (hr : r ∈ support G u) : IsIntegral ℤ r := by
  obtain ⟨j, _, rfl⟩ := (mem_support G u r).mp hr
  exact integral G j

theorem weight_pos (r : ℝ) (hr : r ∈ support G u) : 0 < weight G u r := by
  obtain ⟨j, hj, rfl⟩ := (mem_support G u r).mp hr
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, by simp [hj], sq_pos_of_ne_zero hj⟩

theorem support_moment (k : ℕ) :
    ∃ q : ℚ, (∑ r ∈ support G u, weight G u r * r^k) = (q : ℝ) := by
  obtain ⟨q, hq⟩ := moment G u k
  refine ⟨q, ?_⟩
  let s := univ.filter fun j => R G j u ≠ 0
  have h : ∀ j ∈ s, θ G j ∈ support G u := fun j hj => mem_image_of_mem _ hj
  rw [← hq]
  calc
    _ = ∑ r ∈ support G u, ∑ j ∈ s with θ G j = r, R G j u ^ 2 * θ G j ^ k := by
      apply sum_congr rfl
      intro r _
      rw [weight, Finset.sum_mul]
      refine sum_congr rfl ?_
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ = ∑ j ∈ s, R G j u ^ 2 * θ G j ^ k := sum_fiberwise_of_maps_to h _
    _ = _ := by
      refine Finset.sum_subset (subset_univ _) ?_
      intro j _ hj
      have hz : R G j u = 0 := by simpa [s] using hj
      simp [hz]

def Uc : Matrix V V ℂ := Complex.ofRealHom.mapMatrix (U G)
def Rc : Matrix V V ℂ := Complex.ofRealHom.mapMatrix (R G)

@[simp] theorem URc : Uc G * Rc G = 1 := by rw [Uc, Rc, ← map_mul, UR, map_one]
@[simp] theorem RUc : Rc G * Uc G = 1 := by rw [Uc, Rc, ← map_mul, RU, map_one]

theorem unitU : IsUnit (Uc G) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (RUc G))

theorem spectral_complex :
    G.adjMatrix ℂ = Uc G * Matrix.diagonal (fun j => (θ G j : ℂ)) * Rc G := by
  have hh := congrArg (Complex.ofRealHom.mapMatrix (m := V)) (spectral G)
  rw [map_mul, map_mul, RingHom.mapMatrix_apply, map_adj] at hh
  simp only [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)] at hh
  exact hh

def phase (s a : ℝ) : ℂ := Complex.exp ((-Complex.I * (s : ℂ)) * (a : ℂ))

theorem walk_component (j : V) (s : ℝ) :
    (Rc G *ᵥ Speed.walk G u s) j = phase s (θ G j) * (R G j u : ℂ) := by
  have hi : (Uc G)⁻¹ = Rc G := Matrix.inv_eq_left_inv (RUc G)
  unfold Speed.walk
  rw [spectral_complex, ← hi, ← Matrix.smul_mul, ← Matrix.mul_smul,
    Matrix.exp_conj _ _ (unitU G), hi, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, RUc, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.coe_exp, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, ← Complex.exp_eq_exp_ℂ]
  rfl

theorem phase_norm (s a : ℝ) : ‖phase s a‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_ne (s a : ℝ) : phase s a ≠ 0 := Complex.exp_ne_zero _

theorem phase_div (s x a : ℝ) :
    phase s x / phase s a = Complex.exp ((↑(-(s*(x-a))) : ℂ) * Complex.I) := by
  rw [phase, phase, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma phase_cycle (s x a : ℝ) (m : ℤ) (hm : s * (x-a) = 2 * Real.pi * (m : ℝ)) :
    phase s x = phase s a := by
  apply (div_eq_one_iff_eq (phase_ne s a)).mp
  rw [phase_div, hm]
  convert! Complex.exp_int_mul_two_pi_mul_I (-m) using 2
  push_cast
  ring

lemma phase_shift (s t x a : ℝ) (m : ℤ) (hm : (s - t) * (x-a) = 2 * Real.pi * (m : ℝ)) :
    phase t x = (phase t a / phase s a) * phase s x := by
  have h : phase s x / phase t x = phase s a / phase t a := by
    have hd (r : ℝ) : phase (s-t) r = phase s r / phase t r := by
      rw [phase, phase, phase, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [← hd, ← hd, phase_cycle (s-t) x a m hm]
  have he := (div_eq_div_iff (phase_ne t x) (phase_ne t a)).mp h
  rw [div_mul_eq_mul_div, eq_div_iff (phase_ne s a)]
  rw [mul_comm, ← he, mul_comm]

lemma rc_inj : Function.Injective (Rc G).mulVec :=
  Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (URc G)))

lemma support_nonempty : (support G u).Nonempty := by
  by_contra he
  have hz : Rc G *ᵥ (Pi.single u 1 : V → ℂ) = Rc G *ᵥ 0 := by
    rw [Matrix.mulVec_zero, Matrix.mulVec_single_one]
    funext j
    change (R G j u : ℂ) = 0
    have h : R G j u = 0 := by
      by_contra h
      exact he ⟨θ G j, (mem_support G u _).mpr ⟨j, h, rfl⟩⟩
    rw [h, Complex.ofReal_zero]
  have h1 := congrFun (rc_inj G hz) u
  simp at h1

/-- Phase proportionality on the support suffices for proportional walks. -/
lemma walk_proportional (t s : ℝ) (c : ℂ)
    (h : ∀ x ∈ support G u, phase t x = c * phase s x) :
    Speed.walk G u t = c • Speed.walk G u s := by
  apply rc_inj G
  rw [Matrix.mulVec_smul]
  funext j
  rw [Pi.smul_apply, smul_eq_mul, walk_component, walk_component]
  by_cases hj : R G j u = 0
  · simp [hj]
  · rw [h _ ((mem_support G u _).mpr ⟨j, hj, rfl⟩), mul_assoc]

variable (v : V) {τ : ℝ} {γ : ℂ} (hγ : ‖γ‖ = 1)
    (hp : Speed.walk G u τ = γ • (Pi.single v 1 : V → ℂ))

include hp in
theorem phase_real (x : ℝ) (hx : x ∈ support G u) :
    ∃ r : ℝ, phase τ x = γ * (r : ℂ) := by
  obtain ⟨j, hj, rfl⟩ := (mem_support G u x).mp hx
  have h := walk_component G u j τ
  rw [hp, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h
  change γ * (R G j v : ℂ) = _ at h
  refine ⟨R G j v / R G j u, ?_⟩
  rw [Complex.ofReal_div, ← mul_div_assoc, eq_div_iff (Complex.ofReal_ne_zero.mpr hj)]
  exact h.symm

include hp in
theorem phase_integer (a : ℝ) (ha : a ∈ support G u) (x : ℝ) (hx : x ∈ support G u) :
    ∃ k : ℤ, τ * (x-a) = Real.pi * (k : ℝ) := by
  obtain ⟨r, hr⟩ := phase_real G u v hp x hx
  obtain ⟨q, hq⟩ := phase_real G u v hp a ha
  have hn : γ ≠ 0 := by
    intro h
    exact phase_ne τ x (hr.trans (by rw [h, zero_mul]))
  have h : Real.sin (-(τ * (x-a))) = 0 := by
    rw [← Complex.exp_ofReal_mul_I_im, ← phase_div, hr, hq, mul_div_mul_left _ _ hn,
      ← Complex.ofReal_div, Complex.ofReal_im]
  obtain ⟨n, hn'⟩ := Real.sin_eq_zero_iff.mp h
  exact ⟨-n, by rw [Int.cast_neg]; linarith⟩


include hp in
theorem phase_odd (hne : u ≠ v) (a : ℝ) (ha : a ∈ support G u) :
    ∃ x ∈ support G u, ∃ k : ℤ, Odd k ∧ τ * (x-a) = Real.pi * (k : ℝ) := by
  by_contra hn
  have hsame (x : ℝ) (hx : x ∈ support G u) : phase τ x = phase τ a * phase 0 x := by
    obtain ⟨k,hk⟩ := phase_integer G u v hp a ha x hx
    have hke : Even k := Int.not_odd_iff_even.mp fun h => hn ⟨x, hx, k, h, hk⟩
    obtain ⟨m, hm⟩ := hke
    have hm' : τ * (x-a) = 2 * Real.pi * (m : ℝ) := by
      rw [hk, hm, Int.cast_add]; ring
    rw [phase_cycle τ x a m hm', show phase 0 x = 1 by simp [phase], mul_one]
  have hh := walk_proportional G u τ 0 (phase τ a) hsame
  rw [hp, Speed.walk_zero] at hh
  have he := congrFun hh u
  simp [Pi.single_eq_of_ne hne, (phase_ne τ a).symm] at he

include hγ hp in
/-- Every nontrivial transfer admits a transfer time no larger than π. -/
theorem short_time (ht : 0 < τ) (hne : u ≠ v) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Speed.walk G u t = c • (Pi.single v 1 : V → ℂ) := by
  obtain ⟨a, ha⟩ := support_nonempty G u
  have hrat := moment_rational (weight G u) (weight_pos G u) (support_moment G u)
  obtain ⟨t, ht', hle, he⟩ := compressTime ht ha (support_integral G u) hrat
    (phase_integer G u v hp a ha) (phase_odd G u v hp hne a ha)
  refine ⟨t, ht', hle, (phase t a / phase τ a) * γ, ?_, ?_⟩
  · simp [phase_norm, hγ]
  · have hrel (x : ℝ) (hx : x ∈ support G u) :
        phase t x = phase t a / phase τ a * phase τ x := by
      obtain ⟨m,hm⟩ := he x hx
      exact phase_shift τ t x a m hm
    rw [walk_proportional G u t τ _ hrel, hp, smul_smul]

include hγ hp in
/-- Unconditional lower bounds for the number of vertices and the number of edges.
Only the weak universal time bound π is used. -/
theorem bounds (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 / (2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (4 * Real.pi^2) ≤ G.edgeFinset.card := by
  by_cases heq : u = v
  · subst v
    simp [SimpleGraph.dist_self]
  obtain ⟨t, ht', hle, c, hc, hp'⟩ := short_time G u v hγ hp ht heq
  obtain ⟨hn, hm⟩ := Speed.bounds G u v hc hp' ht'
  constructor
  · exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num))) hn
  · exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le hle 2) (by norm_num))) hm

end PST.Spectral
end
end

-- PST.Integral
section
/-! An integral-gap support consists of integers: its barycentre is rational
by the Hankel argument, and each supported eigenvalue is integral over ℤ. -/
noncomputable section
namespace PST.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u : V)

theorem integral_support {a : ℝ} (ha : a ∈ support G u)
    (h : ∀ x ∈ support G u, ∃ k : ℤ, x - a = (k:ℝ)) :
    ∀ x ∈ support G u, ∃ k : ℤ, x = (k:ℝ) := by
  choose! p hp using h
  let S := support G u
  obtain ⟨m, hm⟩ := Hankel.power_rat (weight G u) (weight_pos G u) (support_moment G u) 1
  simp only [pow_one] at hm
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a, ha⟩).ne'
  let q : ℚ := (m - ∑ x ∈ S, (p x : ℚ)) / S.card
  have hq : a = (q : ℝ) := by
    unfold q
    push_cast
    rw [eq_div_iff hcard, ← hm]
    have hx : (∑ x ∈ S, (p x : ℝ)) = (∑ x ∈ S, x) - S.card * a := by
      calc
        _ = ∑ x ∈ S, (x - a) := Finset.sum_congr rfl fun x hx => (hp x hx).symm
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hx]
    change a * (S.card : ℝ) = (∑ x ∈ S, x) - ((∑ x ∈ S, x) - S.card * a)
    ring
  have hi := support_integral G u a ha
  rw [hq] at hi
  have hiq : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (R := ℤ) (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiq
  have ha' : a = (z : ℝ) := by rw [hq, ← hz]; simp
  intro x hx
  exact ⟨p x + z, by rw [Int.cast_add, ← hp x hx, ← ha']; ring⟩

theorem phase_pi (k : ℤ) :
    phase Real.pi (k : ℝ) = if (k : ZMod 2) = 0 then 1 else -1 := by
  unfold phase
  rw [Complex.ofReal_intCast,
    show -Complex.I * Real.pi * k = (k : ℂ) * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  split
  · next he => exact (ZMod.intCast_eq_zero_iff_even.mp he).neg_one_zpow
  · next ho => exact (Int.not_even_iff_odd.mp (mt ZMod.intCast_eq_zero_iff_even.mpr ho)).neg_one_zpow

end PST.Spectral
end
end

-- PST.Parity
section
/-!
# The mod-two obstruction

Two integral vectors supported respectively on even and odd integer
eigenvalues cannot have the same nonzero reduction modulo 2. We use
successive applications of A − k I rather than working with polynomials.
-/
namespace PST.Parity
open Matrix
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem kernel_disjoint (A : Matrix V V (ZMod 2)) (x : V → ZMod 2)
    (m n : ℕ) (hm : A^m *ᵥ x = 0) (hn : (A - 1)^n *ᵥ x = 0) : x = 0 := by
  induction m generalizing x with
  | zero => simpa using hm
  | succ m ih =>
    have ha : A *ᵥ x = 0 := by
      apply ih
      · rw [mulVec_mulVec, ← pow_succ]
        exact hm
      · have hc : Commute A (A - 1) := (Commute.refl A).sub_right (Commute.one_right A)
        rw [mulVec_mulVec, ← (hc.pow_right n).eq, ← mulVec_mulVec, hn, mulVec_zero]
    clear hm ih
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, sub_mulVec, ha, one_mulVec, zero_sub, mulVec_neg] at hn
      exact ih (neg_eq_zero.mp hn)

def reduce {K : Type*} [Ring K] (x : V → ℤ) : V → K :=
  fun j => (x j : K)

private theorem shift {K : Type*} [CommRing K] (A : Matrix V V ℤ) (x : V → ℤ) (k : ℤ) :
    reduce (K:=K) (A *ᵥ x - k • x) =
      (Int.castRingHom K).mapMatrix A *ᵥ reduce x - (k:K) • reduce x := by
  ext i
  have e := RingHom.map_mulVec (Int.castRingHom K) A x i
  simp only [reduce, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul]
  exact congrArg (fun t : K => t - (k:K) * (x i : K)) e

private theorem shift_component (A : Matrix V V ℤ) (R : Matrix V V ℝ) (θ : V → ℝ)
    (hs : R * (Int.castRingHom ℝ).mapMatrix A = diagonal θ * R)
    (x : V → ℤ) (k : ℤ) (j : V) :
    (R *ᵥ reduce (A *ᵥ x - k • x)) j =
      (θ j - (k:ℝ)) * (R *ᵥ reduce x) j := by
  rw [shift, mulVec_sub, mulVec_smul, mulVec_mulVec, hs, ← mulVec_mulVec,
    Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, sub_mul]

private theorem annihilate (A : Matrix V V ℤ) (L R : Matrix V V ℝ) (θ : V → ℝ)
    (hs : R * (Int.castRingHom ℝ).mapMatrix A = diagonal θ * R) (hl : L * R = 1)
    (c : ZMod 2) (S : Finset V) (x : V → ℤ)
    (hx : ∀ j, (R *ᵥ reduce x) j ≠ 0 → j ∈ S ∧
      ∃ k : ℤ, θ j = (k:ℝ) ∧ (k:ZMod 2) = c) :
    ((Int.castRingHom (ZMod 2)).mapMatrix A - c • (1 : Matrix V V (ZMod 2))) ^ S.card
      *ᵥ reduce x = 0 := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have ho : R *ᵥ reduce x = 0 := by
      ext j
      by_contra hj
      exact Finset.notMem_empty _ (hx j hj).1
    have he : reduce (K:=ℝ) x = 0 := by
      simpa only [mulVec_mulVec, hl, one_mulVec, mulVec_zero] using congrArg (L.mulVec) ho
    have h0 : x = 0 := by
      ext j
      have h := congrFun he j
      simpa [reduce] using h
    simp [h0, reduce, funext_iff]
  | @insert j S hj ih =>
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ,
        ((R *ᵥ reduce x) j = 0 ∨ θ j = (k:ℝ)) ∧ (k:ZMod 2) = c := by
      by_cases hz : (R *ᵥ reduce x) j = 0
      · exact ⟨c.val, Or.inl hz, by simp⟩
      · obtain ⟨k, he, he'⟩ := (hx j hz).2
        exact ⟨k, Or.inr he, he'⟩
    let y := A *ᵥ x - k • x
    have hy : ∀ i, (R *ᵥ reduce y) i ≠ 0 → i ∈ S ∧
        ∃ p : ℤ, θ i = (p:ℝ) ∧ (p:ZMod 2) = c := by
      intro i hi
      unfold y at hi
      rw [shift_component A R θ hs] at hi
      obtain ⟨hθ, hxi⟩ := mul_ne_zero_iff.mp hi
      obtain ⟨hiS, hi'⟩ := hx i hxi
      refine ⟨?_, hi'⟩
      rcases Finset.mem_insert.mp hiS with rfl | h
      · exact (hk.elim hxi (sub_ne_zero.mp hθ)).elim
      · exact h
    rw [Finset.card_insert_of_notMem hj, pow_succ, ← mulVec_mulVec,
      sub_mulVec, smul_mulVec, one_mulVec]
    have h := ih y hy
    unfold y at h
    rwa [shift, hk'] at h

/-- A shared, nonzero residue vector rules out splitting the supports by
parity. This argument requires no assumptions on eigenvalue multiplicities. -/
theorem obstruction (A : Matrix V V ℤ) (L R : Matrix V V ℝ) (θ : V → ℝ)
    (hs : R * (Int.castRingHom ℝ).mapMatrix A = diagonal θ * R) (hl : L * R = 1)
    (x y : V → ℤ) (heq : reduce (K:=ZMod 2) x = reduce y)
    (hn : reduce (K:=ZMod 2) x ≠ 0)
    (hx : ∀ j, (R *ᵥ reduce x) j ≠ 0 → ∃ k : ℤ, θ j = (k:ℝ) ∧ (k:ZMod 2) = 0)
    (hy : ∀ j, (R *ᵥ reduce y) j ≠ 0 → ∃ k : ℤ, θ j = (k:ℝ) ∧ (k:ZMod 2) = 1) :
    False := by
  have h0 := annihilate A L R θ hs hl 0 Finset.univ x
    (fun j hj => ⟨Finset.mem_univ _, hx j hj⟩)
  have h1 := annihilate A L R θ hs hl 1 Finset.univ y
    (fun j hj => ⟨Finset.mem_univ _, hy j hj⟩)
  rw [zero_smul, sub_zero] at h0
  rw [one_smul, ← heq] at h1
  exact hn (kernel_disjoint _ _ _ _ h0 h1)

end
end PST.Parity
end

-- PST.Sharp
section
/-!
# Exclusion of transfer at time π

If transfer occurs at time π, all supported eigenvalue differences are
integers. Hence the support itself is integral. The transfer phase is a
sign ε and the vectors eᵤ + ε eᵥ, eᵤ − ε eᵥ have disjoint parity supports,
contradicting their common nonzero reduction modulo 2.
-/
noncomputable section
namespace PST.Spectral

open Matrix
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) {γ : ℂ} (hpst : Speed.walk G u Real.pi = γ • (Pi.single v 1 : V → ℂ))

include hpst in
private theorem phase_sign {a : ℝ} (ha : a ∈ support G u) (hi : ∃ k : ℤ, a = (k:ℝ)) :
    ∃ ε : ℤ, γ = (ε:ℂ) := by
  obtain ⟨k, rfl⟩ := hi
  obtain ⟨r, he⟩ := phase_real G u v hpst _ ha
  have hγ : ‖γ‖ = 1 := by
    have h := Speed.mass_total G u Real.pi
    rw [hpst, Speed.mass_single, if_pos (Finset.mem_univ v)] at h
    nlinarith [norm_nonneg γ]
  have hr : |r| = 1 := by
    have h := congrArg norm he
    rw [phase_norm, norm_mul, hγ, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.symm
  rw [phase_pi] at he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hr with rfl | rfl <;>
    split_ifs at he <;> simp at he <;>
    first | exact ⟨1, by simpa using he.symm⟩ | exact ⟨-1, by simpa using he.symm⟩ |
      exact ⟨-1, by simpa using congrArg Neg.neg he.symm⟩

private def pair (ε : ℤ) : V → ℤ := Pi.single u 1 + ε • Pi.single v 1

omit [Fintype V] in
private theorem pair_eval {K : Type*} [CommRing K] (ε : ℤ) :
    Parity.reduce (K:=K) (pair u v ε) =
      (Pi.single u 1 : V → K) + (ε:K) • (Pi.single v 1 : V → K) := by
  ext i
  simp only [pair, Parity.reduce, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Pi.single_apply]
  split_ifs <;> simp

private theorem pair_component (ε : ℤ) (j : V) :
    (R G *ᵥ Parity.reduce (pair u v ε)) j = R G j u + (ε:ℝ) * R G j v := by
  rw [pair_eval, mulVec_add, mulVec_smul, mulVec_single_one, mulVec_single_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

include hpst in
theorem noPi (huv : u ≠ v) {θ₀ : ℝ} (h0 : θ₀ ∈ support G u)
    (hgap : ∀ θ ∈ support G u, ∃ k : ℤ, θ - θ₀ = (k : ℝ)) : False := by
  have hi := integral_support G u h0 hgap
  obtain ⟨ε, hε⟩ := phase_sign G u v hpst h0 (hi _ h0)
  have hs : R G * (Int.castRingHom ℝ).mapMatrix (G.adjMatrix ℤ) = diagonal (θ G) * R G := by
    rw [RingHom.mapMatrix_apply, map_adj, spectral G, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, RU, Matrix.one_mul]
  have hv (j : V) : (ε:ℂ) * (R G j v : ℂ) = phase Real.pi (θ G j) * (R G j u : ℂ) := by
    have h := walk_component G u j Real.pi
    rw [hpst, hε, mulVec_smul, mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hz (j : V) (hj : R G j u = 0) : (ε:ℝ) * R G j v = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, hv, hj]
    simp
  refine Parity.obstruction (G.adjMatrix ℤ) (U G) (R G) (θ G) hs (UR G)
    (pair u v ε) (pair u v (-ε)) ?_ ?_ ?_ ?_
  · rw [pair_eval (K:=ZMod 2), pair_eval (K:=ZMod 2), Int.cast_neg]
    have h : ∀ x : ZMod 2, -x = x := by decide
    rw [h]
  · intro h
    rw [pair_eval (K:=ZMod 2)] at h
    have h' := congrFun h u
    simp [Pi.single_eq_of_ne huv] at h'
  · intro j hj
    rw [pair_component] at hj
    have hn : R G j u ≠ 0 := fun h => hj (by rw [hz j h, h, add_zero])
    obtain ⟨k, hk⟩ := hi _ ((mem_support G u _).mpr ⟨j, hn, rfl⟩)
    refine ⟨k, hk, ?_⟩
    by_contra h
    apply hj
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, hv,
      hk, phase_pi, if_neg h]
    ring_nf
    simp
  · intro j hj
    rw [pair_component, Int.cast_neg, neg_mul] at hj
    have hn : R G j u ≠ 0 := fun h => hj (by rw [hz j h, h, neg_zero, add_zero])
    obtain ⟨k, hk⟩ := hi _ ((mem_support G u _).mpr ⟨j, hn, rfl⟩)
    refine ⟨k, hk, ?_⟩
    by_contra h
    have hk0 : (k:ZMod 2) = 0 := (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ h
    apply hj
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast, hv,
      hk, phase_pi, if_pos hk0]
    simp

end PST.Spectral
end
end

-- PST.Strong
section
/-!
# Universal diameter-versus-size estimates for perfect state transfer

The parity obstruction eliminates the exceptional compressed time π.
Combining this fact with the cut speed bound gives the two constants in
Theorem 1.1 of the quadratic manuscript.
-/
namespace PST.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) {τ : ℝ} {γ : ℂ} (hγ : ‖γ‖ = 1)
    (hp : Speed.walk G u τ = γ • (Pi.single v 1 : V → ℂ))

include hp in
/-- Transfer forces reachability, so the distance in the estimates is a genuine
shortest-path distance, even when the ambient graph is disconnected. -/
theorem reachable : G.Reachable u v := by
  classical
  let S : Finset V := Finset.univ.filter (G.Reachable u)
  have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hder (s : ℝ) : HasDerivAt (fun b => Speed.mass S (Speed.walk G u b)) 0 s := by
    have h := HasDerivAt.fun_sum (u := S) fun (x : V) _ => Speed.coordinate_deriv G u s x
    have he : (∑ x ∈ S, ∑ y, Speed.current G (Speed.walk G u s) x y) = 0 := by
      refine Eq.trans ?_ (Speed.internal_zero G (Speed.walk G u s) S)
      refine Finset.sum_congr rfl ?_
      intro x hx
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro y _ hy
      have ha : ¬G.Adj x y := fun a => hy (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hx).2).trans a.reachable⟩)
      simp [Speed.current, ha]
    rw [he] at h
    exact h
  have hm := is_const_of_deriv_eq_zero (f := fun b => Speed.mass S (Speed.walk G u b))
    (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) 0 τ
  have h0 : Speed.mass S (Speed.walk G u 0) = 1 := by
    rw [Speed.walk_zero]
    simpa [hu] using Speed.mass_single S u 1
  by_contra hn
  have hv : v ∉ S := fun hv => hn (Finset.mem_filter.mp hv).2
  rw [h0, hp, Speed.mass_single, if_neg hv] at hm
  exact one_ne_zero hm

include hγ hp

/-- Every nontrivial transfer admits a transfer time no larger than π/√2. -/
theorem short_time_sharp (ht : 0 < τ) (hne : u ≠ v) :
    ∃ t : ℝ, 0 < t ∧ t ≤ Real.pi / Real.sqrt 2 ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Speed.walk G u t = c • (Pi.single v 1 : V → ℂ) := by
  obtain ⟨a, ha⟩ := support_nonempty G u
  have hrat := moment_rational (weight G u) (weight_pos G u) (support_moment G u)
  have lift (t : ℝ) (he : ∀ x ∈ support G u, ∃ k : ℤ,
      (τ - t) * (x - a) = 2 * Real.pi * (k : ℝ)) :
      Speed.walk G u t = ((phase t a / phase τ a) * γ) • (Pi.single v 1 : V → ℂ) := by
    have hrel (x : ℝ) (hx : x ∈ support G u) :
        phase t x = phase t a / phase τ a * phase τ x := by
      obtain ⟨m,hm⟩ := he x hx
      exact phase_shift τ t x a m hm
    rw [walk_proportional G u t τ _ hrel, hp, smul_smul]
  obtain ⟨t, ht', hle, he⟩ := compressTimeStrong ht ha (support_integral G u) hrat
    (phase_integer G u v hp a ha) (phase_odd G u v hp hne a ha)
    (fun hgap he => noPi G u v (lift Real.pi he) hne ha hgap)
  exact ⟨t, ht', hle, _, by simp [phase_norm, hγ], lift t he⟩

/-- The two time-independent estimates for every finite simple graph. -/
theorem bounds_sharp (ht : 0 < τ) :
    (G.dist u v : ℝ)^2 / (Real.sqrt 2 * Real.pi) ≤ Fintype.card V ∧
    (G.dist u v : ℝ)^3 / (2 * Real.pi^2) ≤ G.edgeFinset.card := by
  by_cases heq : u = v
  · subst v
    simp [SimpleGraph.dist_self]
  obtain ⟨t, ht', hle, c, hc, hp'⟩ := short_time_sharp G u v hγ hp ht heq
  obtain ⟨hn, hm⟩ := Speed.bounds G u v hc hp' ht'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₁ : 2 * t ≤ Real.sqrt 2 * Real.pi := by
    apply (mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 by norm_num)).trans
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [mul_right_comm (Real.sqrt 2), ← sq, hs]
  have h₂ : 4 * t^2 ≤ 2 * Real.pi^2 := by
    have hsq := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow, mul_pow, hs] at hsq
    norm_num at hsq
    exact hsq
  exact ⟨(div_le_div_of_nonneg_left (by positivity) (by positivity) h₁).trans hn,
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h₂).trans hm⟩

end PST.Spectral
end

-- PST.Minimum
section
/-!
# The extremal functions
We take minima over actual finite graphs, with no fixed transfer time and
no quotient assumption. The two minima need not have the same witness.
-/
namespace PST

open Asymptotics Filter

/-- Feasible pairs (number of vertices, number of edges). -/
def Feasible (d n m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V) (τ : ℝ),
      G.Connected ∧ G.dist u v = d ∧ Transfers G u v τ ∧
      Fintype.card V = n ∧ G.edgeFinset.card = m

noncomputable def minOrder (d : ℕ) : ℕ := sInf { n | ∃ m, Feasible d n m }
noncomputable def minEdges (d : ℕ) : ℕ := sInf { m | ∃ n, Feasible d n m }

theorem feasible_upper (d : ℕ) (hd : 2 ≤ d) :
    ∃ n m, Feasible d n m ∧ n ≤ cost * d^2 ∧ m ≤ cost * 4096 * d^3 := by
  obtain ⟨V, f, e, G, a, u, v, hV, hE, hc, _, _, he, _, _, ht, _⟩ := quadratic d hd
  exact ⟨_, _, ⟨V, f, e, G, a, u, v, _, hc, he, ht, rfl, rfl⟩, hV, by omega⟩

theorem Feasible.lower {d n m : ℕ} (h : Feasible d n m) :
    (d : ℝ)^2 ≤ (Real.sqrt 2 * Real.pi) * n ∧ (d : ℝ)^3 ≤ (2*Real.pi^2) * m := by
  obtain ⟨V, f, e, G, a, u, v, τ, _, rfl, ⟨ht, γ, hγ, he⟩, rfl, rfl⟩ := h
  obtain ⟨b₁, b₂⟩ := Spectral.bounds_sharp G u v hγ he ht
  exact ⟨(div_le_iff₀' (by positivity)).mp b₁, (div_le_iff₀' (by positivity)).mp b₂⟩

/-- Both natural-number infima are attained at every distance in the range. -/
theorem attained (d : ℕ) (hd : 2 ≤ d) :
    (∃ m, Feasible d (minOrder d) m) ∧ (∃ n, Feasible d n (minEdges d)) := by
  obtain ⟨n, m, h, _⟩ := feasible_upper d hd
  exact ⟨Nat.sInf_mem (s := {a | ∃ b, Feasible d a b}) ⟨n, m, h⟩,
    Nat.sInf_mem (s := {b | ∃ a, Feasible d a b}) ⟨m, n, h⟩⟩

theorem minima (d : ℕ) (hd : 2 ≤ d) :
    ((minOrder d : ℝ) ≤ cost * (d : ℝ)^2 ∧
      (d : ℝ)^2 ≤ (Real.sqrt 2 * Real.pi) * minOrder d) ∧
    ((minEdges d : ℝ) ≤ (cost * 4096 : ℕ) * (d : ℝ)^3 ∧
      (d : ℝ)^3 ≤ (2*Real.pi^2) * minEdges d) := by
  obtain ⟨n, m, h, hn, hm⟩ := feasible_upper d hd
  obtain ⟨⟨m', h₁⟩, ⟨n', h₂⟩⟩ := attained d hd
  have ho : minOrder d ≤ n := Nat.sInf_le ⟨m, h⟩
  have he : minEdges d ≤ m := Nat.sInf_le ⟨n, h⟩
  exact ⟨⟨by exact_mod_cast ho.trans hn, h₁.lower.1⟩,
    ⟨by exact_mod_cast he.trans hm, h₂.lower.2⟩⟩


/-- Convert a pair of explicit inequalities to mathlib's Θ notation. -/
theorem theta_of_bounds {f : ℕ → ℕ} {k : ℕ} {C D : ℝ}
    (h : ∀ d : ℕ, 2 ≤ d → (f d : ℝ) ≤ C * (d:ℝ)^k ∧ (d:ℝ)^k ≤ D * f d) :
    (fun d : ℕ => (f d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^k) := by
  constructor
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with d hd
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ↑(f d)),
      abs_of_nonneg (show (0:ℝ) ≤ (d:ℝ)^k by positivity)]
    exact (h d hd).1
  · refine isBigO_iff.mpr ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with d hd
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ↑(f d)),
      abs_of_nonneg (show (0:ℝ) ≤ (d:ℝ)^k by positivity)]
    exact (h d hd).2

/-- The minimum order of a connected simple graph with PST at distance d. -/
theorem orderTheta :
    (fun d : ℕ => (minOrder d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^2) :=
  theta_of_bounds (C := cost) (D := Real.sqrt 2 * Real.pi) fun d hd => (minima d hd).1

/-- The corresponding size (edge count) problem. -/
theorem edgesTheta :
    (fun d : ℕ => (minEdges d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^3) :=
  theta_of_bounds (C := (cost*4096 : ℕ)) (D := 2*Real.pi^2) fun d hd => (minima d hd).2

end PST
end

-- PST.OrdinaryCertificate
section
/-! # Comparing ordinary and pseudo-equitable certificates at the same scale

The degree data in the square-class argument are forced by the certificate
equations when weights are constant in each layer.
-/

namespace PST.Certificate
open Finset Ordinary

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {d t : ℕ} (C : Certificate G u v d t)

/-- Constancy within cells, i.e. ordinary equitability in this setting. -/
def Uniform : Prop := ∀ x y, C.rank x = C.rank y → C.w x = C.w y

private theorem local_count (x : V) (p : ℕ → Prop) [DecidablePred p] (k : ℕ)
    (he : ∀ j, p j ↔ j = k) (z : ℕ) (hz : ∀ y, C.rank y = k → C.w y = z) :
    (∑ y ∈ G.neighborFinset x, if p (C.rank y) then C.w y else 0) =
    ((cell C.rank k).filter (G.Adj x)).card * z := by
  rw [← sum_filter, SimpleGraph.neighborFinset_eq_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr ?_ ?_
  · ext y
    simp [cell, he, and_comm]
  · intro y hy
    exact hz y (mem_filter.mp (mem_filter.mp hy).1).2

theorem uniform_data (h : C.Uniform) : ∃ A : Data G d t, A.rank = C.rank := by
  classical
  have occ : ∀ k : ℕ, ∃ x : V, k ≤ d → C.rank x = k := by
    intro k
    by_cases hk : k ≤ d
    · obtain ⟨x,hx⟩ := C.occupied k hk
      exact ⟨x, fun _ => hx⟩
    · exact ⟨u,fun he => False.elim (hk he)⟩
  choose x hx using occ
  let z := fun k => C.w (x k)
  let b := fun k => ((cell C.rank (k+1)).filter (G.Adj (x k))).card
  let c := fun k => ((cell C.rank k).filter (G.Adj (x (k+1)))).card
  have eq (k : ℕ) (hk : k ≤ d) (y : V) (hy : C.rank y = k) : C.w y = z k :=
    h _ _ (hy.trans (hx k hk).symm)
  have hu (k : ℕ) (hk : k < d) (y : V) (hy : C.rank y = k) :
      ((cell C.rank (k+1)).filter (G.Adj y)).card * z (k+1) = t*(d-k)*z k := by
    have h₁ := C.upper y
    rw [C.local_count y (fun j => C.rank y + 1 = j) (k+1) (fun _ => by omega)
      (z (k+1)) (eq (k+1) hk), hy, eq k hk.le y hy] at h₁
    exact h₁
  have hl (k : ℕ) (hk : k < d) (y : V) (hy : C.rank y = k+1) :
      ((cell C.rank k).filter (G.Adj y)).card * z k = t*(k+1)*z (k+1) := by
    have h₁ := C.lower y
    rw [C.local_count y (fun j => j + 1 = C.rank y) k (fun _ => by omega)
      (z k) (eq k hk.le), hy, eq (k+1) hk y hy] at h₁
    exact h₁
  have hb (k : ℕ) (hk : k < d) : b k * z (k+1) = t*(d-k)*z k :=
    hu k hk _ (hx k hk.le)
  have hc (k : ℕ) (hk : k < d) : c k * z k = t*(k+1)*z (k+1) :=
    hl k hk _ (hx _ hk)
  refine ⟨⟨C.rank, b, c, C.bound, ?_, ?_, ?_, ?_⟩, rfl⟩
  · have h₀ : cell C.rank 0 = {u} := by ext y; simp [cell, C.left]
    rw [h₀, card_singleton]
  · intro k hk y hy
    exact Nat.eq_of_mul_eq_mul_right (C.pos (x (k+1)))
      ((hu k hk y (mem_filter.mp hy).2).trans (hb k hk).symm)
  · intro k hk y hy
    exact Nat.eq_of_mul_eq_mul_right (C.pos (x k))
      ((hl k hk y (mem_filter.mp hy).2).trans (hc k hk).symm)
  · intro k hk
    apply Nat.eq_of_mul_eq_mul_right (C.pos (x k))
    change b k * c k * z k = _ * z k
    calc
      _ = b k * (c k * z k) := by ring
      _ = t*(k+1)*(b k * z (k+1)) := by rw [hc k hk]; ring
      _ = _ := by rw [hb k hk]; ring

include C in
/-- Any ordinary certificate pays at least exponentially in d. -/
theorem ordinary_lower (hd : 0 < d) (h : C.Uniform) :
    2^(d - 8*d.sqrt) ≤ Fintype.card V := by
  obtain ⟨A, _⟩ := C.uniform_data h
  exact A.graph_bound hd C.tpos

/-- Every positive integer scale admits an ordinary certificate with
at most a t² overhead over the cube. -/
theorem ordinary_upper (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (a b : W) (D : Certificate H a b d t),
      Fintype.card W = 2 + t^2 * (2^d - 2) ∧ D.Uniform := by
  obtain ⟨W, hW, H, hH, a, b, A, D, he, hr, hw⟩ := Cube.ordinary_upper hd ht
  exact ⟨W, hW, H, hH, a, b, D, he, fun x y e => hw x y (hr ▸ e)⟩

end PST.Certificate
end

-- PST.Extrema
section
/-! # Realizing one and the same scaled path
The only distinction between these two minima is whether weights must be
constant within any given rank. -/

namespace PST

open Filter Asymptotics Topology

/-- Admissible orders; `uniform` selects the ordinary version. -/
def realizes (uniform : Bool) (t d n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v : V) (C : Certificate G u v d t),
        Fintype.card V = n ∧ (uniform = true → C.Uniform)

noncomputable def leastOrder (uniform : Bool) (t d : ℕ) : ℕ :=
  sInf { n | realizes uniform t d n }

theorem leastOrder_spec {d t : ℕ} (b : Bool) (hd : 2 ≤ d) (ht : 0 < t) :
    realizes b t d (leastOrder b t d) ∧ leastOrder b t d ≤ 2 + t^2 * (2^d - 2) := by
  obtain ⟨V, f, G, a, u, v, C, he, hu⟩ := Certificate.ordinary_upper hd ht
  have h : realizes b t d (2 + t^2 * (2^d - 2)) := ⟨V, f, G, a, u, v, C, he, fun _ => hu⟩
  exact ⟨Nat.sInf_mem (s := { n | realizes b t d n }) ⟨_, h⟩, Nat.sInf_le h⟩

theorem ordinary_bounds {d t : ℕ} (hd : 2 ≤ d) (ht : 0 < t) :
    2^(d - 8*d.sqrt) ≤ leastOrder true t d ∧
      leastOrder true t d ≤ 2 + t^2 * (2^d - 2) := by
  obtain ⟨⟨V, f, G, a, u, v, C, he, hu⟩, h⟩ := leastOrder_spec true hd ht
  exact ⟨he ▸ C.ordinary_lower (by omega) (hu rfl), h⟩

theorem pseudo_bounds {d : ℕ} (hd : 2 ≤ d) :
    (leastOrder false 4096 d : ℝ) ≤ cost * (d:ℝ)^2 ∧
      (d:ℝ)^2 ≤ (Real.sqrt 2 * Real.pi) * leastOrder false 4096 d := by
  classical
  obtain ⟨V, f, _, G, a, u, v, hn, _, _, _, _, _, ⟨C⟩, _⟩ := quadratic d hd
  have hv : realizes false 4096 d (Fintype.card V) :=
    ⟨V, f, G, a, u, v, C, rfl, fun h => by contradiction⟩
  have hlo : leastOrder false 4096 d ≤ Fintype.card V := Nat.sInf_le hv
  refine ⟨by exact_mod_cast hlo.trans hn, ?_⟩
  obtain ⟨W, fw, H, ah, x, y, D, he, _⟩ := (leastOrder_spec false hd (by decide : 0 < 4096)).1
  have hf : Feasible d (Fintype.card W) H.edgeFinset.card :=
    ⟨W, fw, inferInstance, H, ah, x, y, Real.pi / (2 * ((4096 : ℕ) : ℝ)), D.connected, D.distance,
     ⟨by positivity, (-Complex.I)^d, by simp, D.transfer⟩, rfl, rfl⟩
  rw [← he]
  exact hf.lower.1

theorem pseudoTheta :
    (fun d : ℕ => (leastOrder false 4096 d : ℝ)) =Θ[atTop] (fun d : ℕ => (d:ℝ)^2) :=
  theta_of_bounds (C := cost) (D := Real.sqrt 2 * Real.pi) fun _ hd => pseudo_bounds hd


/-- The exponent lost in the ordinary lower bound is sublinear. -/
private theorem sqrt_loss :
    Tendsto (fun d : ℕ => (d.sqrt : ℝ) / d) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => Real.sqrt (1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro d; positivity
  · intro d
    have hd : (d.sqrt : ℝ)^2 ≤ (d : ℝ) := by exact_mod_cast Nat.sqrt_le' d
    have hle : (d.sqrt : ℝ) ≤ Real.sqrt (d : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hd
    dsimp only
    rw [Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ)), Real.sqrt_one, ← Real.sqrt_div_self']
    exact div_le_div_of_nonneg_right hle (by positivity)

/-- The order of the ordinary minimum is 2^(d+o(d)), for each fixed
positive integer scale. The ratio uses actual real logarithms. -/
theorem ordinary_rate {t : ℕ} (ht : 0 < t) :
    Tendsto (fun d : ℕ => Real.log (leastOrder true t d) / (d : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  let b : ℝ := 2 + (t : ℝ)^2
  have lo : Tendsto (fun d : ℕ => Real.log 2 - (8 * Real.log 2) * ((d.sqrt : ℝ) / d))
      atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := Real.log 2) (f := atTop)).sub
      (sqrt_loss.const_mul (8 * Real.log 2))
  have hi : Tendsto (fun d : ℕ => Real.log 2 + Real.log b / (d : ℝ))
      atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log b)).const_add (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := (ordinary_bounds hd ht).1
    have he : (2:ℝ)^(d - 8*d.sqrt) ≤ leastOrder true t d := by exact_mod_cast h
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hl
    have hc : (d:ℝ) ≤ (↑(d - 8*d.sqrt) : ℝ) + 8*(d.sqrt:ℝ) := by
      exact_mod_cast (show d ≤ d - 8*d.sqrt + 8*d.sqrt by omega)
    rw [← mul_div_assoc, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hl, mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hl, hu⟩ := ordinary_bounds hd ht
    have hn : 0 < (leastOrder true t d : ℝ) := by
      exact_mod_cast ((by positivity : 0 < 2^(d - 8*d.sqrt)).trans_le hl)
    have hu' : leastOrder true t d ≤ (2+t^2)*2^d := by
      rw [add_mul]
      have hs := Nat.mul_le_mul_left (t^2) (Nat.sub_le (2^d) 2)
      have := Nat.pow_pos (n := d) (by decide : 0 < 2)
      omega
    have hb : 0 < b := by unfold b; positivity
    have hr : (leastOrder true t d : ℝ) ≤ b * 2^d := by unfold b; exact_mod_cast hu'
    have hlog := Real.log_le_log hn hr
    rw [Real.log_mul hb.ne' (by positivity), Real.log_pow] at hlog
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hlog]

end PST
end

-- PST.Realization
section
/-! The two predicates for the inverse problem can be phrased entirely
in terms of the usual real, normalized partition matrix. -/

namespace PST

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {d t : ℕ}

def Pseudo.Uniform (D : Pseudo G u v d t) : Prop :=
  ∀ x y, D.rank x = D.rank y → D.S x (D.rank x) = D.S y (D.rank y)

theorem Pseudo.uniform_cert (D : Pseudo G u v d t) (h : D.Uniform) : D.cert.Uniform := by
  intro x y he
  have hr : D.rank x = D.rank y := Fin.ext he
  apply Nat.cast_injective (R := ℝ)
  change (D.weights x : ℝ) = (D.weights y : ℝ)
  rw [D.weights_eq, D.weights_eq, Pseudo.w, Pseudo.w, h x y hr, hr]

theorem Certificate.uniform_pseudo (C : Certificate G u v d t) (h : C.Uniform) :
    C.pseudo.Uniform := by
  intro x y he
  change C.columns x _ = C.columns y _
  rw [C.columns_apply, C.columns_apply, if_pos (show C.rank x = (C.pseudo.rank x).val from rfl),
    if_pos (show C.rank y = (C.pseudo.rank y).val from rfl), he]
  exact congrArg (fun n : ℕ => (n : ℝ) / Real.sqrt (C.mass (C.pseudo.rank y)))
    (h x y (congrArg Fin.val he))

/-- No discrete restriction is hidden in the definitions of the minima.
With b = true the positive entry of a row is constant on its cell. -/
theorem realizes_iff {b : Bool} {n : ℕ} :
    realizes b t d n ↔
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
      (x y : W) (D : Pseudo H x y d t), Fintype.card W = n ∧ (b = true → D.Uniform) := by
  constructor
  · rintro ⟨W, fw, H, a, x, y, C, he, hu⟩
    exact ⟨W, fw, H, a, x, y, C.pseudo, he, fun h => C.uniform_pseudo (hu h)⟩
  · rintro ⟨W, fw, H, a, x, y, D, he, hu⟩
    exact ⟨W, fw, H, a, x, y, D.cert, he, fun h => D.uniform_cert (hu h)⟩

end PST
end

-- Paper
section
/-!
# The statements of the quadratic manuscript in matrix notation

Run: lake build Paper; then inspect the main declarations in Audit.lean.
The definitions below use mathlib directly. The proofs, but not the
statements of the main theorems, refer to the PST project.
-/
open Matrix Finset Asymptotics Filter Topology
noncomputable section
namespace Paper

/-- Formula (1.1): d edges, coordinates 0,...,d. -/
def J (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then Real.sqrt ((j.val * (d + 1 - j.val) : ℕ) : ℝ)
    else if j.val + 1 = i.val then Real.sqrt ((i.val * (d + 1 - i.val) : ℕ) : ℝ)
    else 0

variable {V : Type*} [Fintype V]

/-- A real partition matrix as in (2.1). No distances or rationality
assumed. "ordinary" requires the positive entries to be constant per cell.
An empty cell is impossible because the columns are orthonormal. -/
def Realizes (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (d t : ℕ) (ordinary : Bool) : Prop :=
  ∃ (r : V → Fin (d+1)) (S : Matrix V (Fin (d+1)) ℝ),
    (∀ x, (r x).val = 0 ↔ x = u) ∧ (∀ x, (r x).val = d ↔ x = v) ∧
    (∀ x, 0 < S x (r x)) ∧ (∀ x j, r x ≠ j → S x j = 0) ∧
    Sᵀ * S = 1 ∧ G.adjMatrix ℝ * S = S * ((t : ℝ) • J d) ∧
    (ordinary = true → ∀ x y, r x = r y → S x (r x) = S y (r y))

/-- Actual minimum order for the inverse problem, with singleton ends. -/
def least (ordinary : Bool) (t d : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W)
    (_ : DecidableRel G.Adj) (u v : W), Fintype.card W = n ∧ Realizes G u v d t ordinary}

/-- We only use these minima with t positive and d at least two. -/
def P := least false
def E := least true






variable {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {d t : ℕ}

theorem path_eq (d t : ℕ) : PST.krawtchouk d t = (t : ℝ) • J d := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply]
  by_cases h : i.val + 1 = j.val
  · rw [if_pos h, PST.krawtchouk_edge h]
  rw [if_neg h]
  by_cases h' : j.val + 1 = i.val
  · rw [if_pos h']
    have he : PST.krawtchouk d t i j = PST.krawtchouk d t j i := by
      simp [PST.krawtchouk, mul_comm]
    rw [he, PST.krawtchouk_edge h']
  rw [if_neg h', PST.krawtchouk_off h h', mul_zero]

theorem bridge {b : Bool} (ht : 0 < t) :
    Realizes G u v d t b ↔ ∃ D : PST.Pseudo G u v d t, b = true → D.Uniform := by
  constructor
  · rintro ⟨r,S,l,h,p,z,i,a,c⟩
    rw [← path_eq] at a
    exact ⟨⟨r,S,ht,l,h,p,z,i,a⟩, c⟩
  · rintro ⟨D,h⟩
    exact ⟨D.rank,D.S,D.left,D.right,D.pos,D.zero,D.iso,by rw [← path_eq, D.act],h⟩

theorem least_eq (b : Bool) (ht : 0 < t) (d : ℕ) :
    least b t d = PST.leastOrder b t d := by
  unfold least PST.leastOrder
  apply congrArg sInf
  ext n
  simp only [Set.mem_setOf_eq, PST.realizes_iff]
  constructor
  · rintro ⟨W,f,H,a,x,y,e,h⟩
    obtain ⟨D,c⟩ := (bridge ht).mp h
    exact ⟨W,f,H,a,x,y,D,e,c⟩
  · rintro ⟨W,f,H,a,x,y,D,e,c⟩
    exact ⟨W,f,H,a,x,y,e,(bridge ht).mpr ⟨D,c⟩⟩







/-- Theorem 1.2, written using only the real matrix definition above. -/
theorem thm12 :
    ((fun d : ℕ => (P 4096 d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^2)) ∧
    Tendsto (fun d : ℕ => Real.log (E 4096 d) / (d : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have h : 0 < (4096 : ℕ) := by decide
  simpa only [P, E, least_eq _ h] using And.intro PST.pseudoTheta (PST.ordinary_rate h)















end Paper
end
end

open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
theorem solution :
    ((fun d : ℕ => (P 4096 d : ℝ)) =Θ[atTop] (fun d : ℕ => (d : ℝ)^2)) ∧
    Tendsto (fun d : ℕ => Real.log (E 4096 d) / (d : ℝ)) atTop (𝓝 (Real.log 2)) := Paper.thm12
