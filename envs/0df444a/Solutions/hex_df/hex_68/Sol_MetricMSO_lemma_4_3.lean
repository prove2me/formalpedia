-- Prove2me | solution 1 for MetricMSO.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T10:27:04.357691+00:00
-- url     : https://prove2.me/submissions/a822b6d5-d636-4011-98b7-131ffd301289

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring.RingNF
import Definitions.hex_4b.hex_f1.Def_MetricMSO_Formula
import Definitions.hex_2c.hex_0b.Def_MetricMSO_Instance
import Definitions.hex_70.hex_9c.Def_MetricMSO_IsShortestPathSet
import Definitions.hex_a6.hex_9b.Def_MetricMSO_EqGC
import Definitions.hex_3b.hex_82.Def_MetricMSO_Sat
import Definitions.hex_b6.hex_ce.Def_MetricMSO_IsCMSO1
import Definitions.hex_b5.hex_92.Def_MetricMSO_certSP
import Definitions.hex_6e.hex_50.Def_MetricMSO_certEqGC
import Definitions.hex_15.hex_50.Def_MetricMSO_cbl
import Definitions.hex_3c.hex_99.Def_MetricMSO_arcBeta
import Definitions.hex_81.hex_18.Def_MetricMSO_sigma

set_option autoImplicit false
section

/-!
Checked arithmetic and path-sum groundwork for MetricMSO Lemma 4.2.
Includes the exact card theorem below, with the verified 4.1 dependency. The
graph-theoretic lifting and extension are proved locally.
-/

namespace FPTFoundation.Metric42

/-- A multiple of the modulus with absolute value smaller than it is zero. -/
theorem eq_zero_of_intCast_eq_zero_of_abs_lt
    {N : ℕ} {x : ℤ} (h : (x : ZMod N) = 0) (hx : |x| < (N : ℤ)) : x = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x N).mp h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.abs_eq_natAbs] at hx
  rw [Int.natAbs_natCast]
  exact Int.ofNat_lt.mp hx

/-- Two representatives in [-K,K] coincide if the modulus exceeds 2K. -/
theorem small_representative_unique {N : ℕ} {K x y : ℤ}
    (hN : 2 * K < (N : ℤ)) (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hcast : (x : ZMod N) = (y : ZMod N)) : x = y := by
  have hc : ((x - y : ℤ) : ZMod N) = 0 := by rw [Int.cast_sub, hcast, sub_self]
  have hsmall : |x - y| < (N : ℤ) := (abs_sub x y).trans_lt (by omega)
  have hz := eq_zero_of_intCast_eq_zero_of_abs_lt hc hsmall
  omega

/-- Signed sum of an arbitrary oriented edge weight along a walk. -/
def walkWeight {V : Type} {G : SimpleGraph V} (d : V → V → ℤ) :
    {a b : V} → G.Walk a b → ℤ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => d a b + walkWeight d p

/-- Modular edge differences telescope on a walk. -/
theorem walkWeight_cast {V : Type} {G : SimpleGraph V} {N : ℕ}
    (d : V → V → ℤ) (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b → (d a b : ZMod N) = c b - c a)
    {a b : V} (p : G.Walk a b) :
    (walkWeight d p : ZMod N) = c b - c a := by
  induction p with
  | nil => simp [walkWeight]
  | cons h _ ih =>
    simp only [walkWeight, Int.cast_add, hc _ _ h, ih]
    rw [add_comm, sub_add_sub_cancel]

theorem abs_walkWeight_le {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) {K : ℤ} (_hK : 0 ≤ K)
    (hd : ∀ a b, G.Adj a b → |d a b| ≤ K)
    {a b : V} (p : G.Walk a b) :
    |walkWeight d p| ≤ K * (p.length : ℤ) := by
  induction p with
  | nil => simp [walkWeight]
  | cons h p ih =>
    simp only [walkWeight, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one]
    simpa only [add_comm] using (abs_add_le _ _).trans (add_le_add (hd _ _ h) ih)

/-- A short closed walk has zero integral period for bounded modular increments. -/
theorem short_closed_walk_zero {V : Type} {G : SimpleGraph V} {N : ℕ}
    (d : V → V → ℤ) (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b → (d a b : ZMod N) = c b - c a)
    {K : ℤ} (hK : 0 ≤ K) (hd : ∀ a b, G.Adj a b → |d a b| ≤ K)
    {a : V} (p : G.Walk a a) (hlen : K * (p.length : ℤ) < (N : ℤ)) :
    walkWeight d p = 0 := by
  apply eq_zero_of_intCast_eq_zero_of_abs_lt
  · rw [walkWeight_cast d c hc p, sub_self]
  · exact (abs_walkWeight_le d hK hd p).trans_lt hlen


@[simp] theorem walkWeight_append {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkWeight d (p.append q) = walkWeight d p + walkWeight d q := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ _ ih => simp [walkWeight, ih, add_assoc]

theorem walkWeight_reverse {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (p : G.Walk a b) :
    walkWeight d p.reverse = -walkWeight d p := by
  induction p with
  | nil => simp [walkWeight]
  | cons h _ ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkWeight_append, walkWeight, ih, add_zero,
      hs _ _ h]
    omega

/-- Zero periods give path independence, without any connectivity hypothesis. -/
theorem walkWeight_path_independent {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hzero : ∀ (a : V) (p : G.Walk a a), walkWeight d p = 0)
    {a b : V} (p q : G.Walk a b) :
    walkWeight d p = walkWeight d q := by
  have h := hzero a (p.append q.reverse)
  rw [walkWeight_append, walkWeight_reverse d hs] at h
  omega

/-- McShane's finite minimum formula in the integer-valued setting.
The integer score d can be supplied by graph distances on one component. -/
theorem finite_lipschitz_extension {V : Type} (s : Finset V) (hne : s.Nonempty)
    (q : V → ℤ) (d : V → V → ℤ) (R : V → V → Prop)
    (hzero : ∀ a ∈ s, d a a = 0)
    (hq : ∀ a ∈ s, ∀ b ∈ s, q b ≤ q a + d a b)
    (hedge : ∀ a ∈ s, ∀ x y, R x y → |d a y - d a x| ≤ 1) :
    ∃ q' : V → ℤ, (∀ a ∈ s, q' a = q a) ∧ ∀ x y, R x y → |q' y - q' x| ≤ 1 := by
  let scores (x : V) : Finset ℤ := s.image (fun a => q a + d a x)
  have hne' (x : V) : (scores x).Nonempty := hne.image _
  let q' (x : V) : ℤ := (scores x).min' (hne' x)
  have below (a : V) (ha : a ∈ s) (x : V) : q' x ≤ q a + d a x :=
    (scores x).min'_le _ (Finset.mem_image_of_mem _ ha)
  have attained (x : V) : ∃ a ∈ s, q a + d a x = q' x :=
    Finset.mem_image.mp ((scores x).min'_mem (hne' x))
  refine ⟨q', ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, herm⟩ := attained x
    have h := below x hx x
    have he := hq a ha x hx
    rw [hzero x hx, add_zero] at h
    omega
  · intro x y hxy
    obtain ⟨a, ha, has⟩ := attained x
    obtain ⟨b, hb, hbs⟩ := attained y
    have ha' := below a ha y
    have hb' := below b hb x
    have hda := abs_le.mp (hedge a ha x y hxy)
    have hdb := abs_le.mp (hedge b hb x y hxy)
    exact abs_le.mpr (by omega)


/-- Parity descent for integral periods. If every period can be halved while
staying in the same class, then every period is zero. In the intended use,
the class is the image of the integral circulation lattice. Subtracting a
parity-matching sum of short cycles changes no period; the even residual is
then divided by two. -/
theorem integer_periods_zero_of_halving (S : Set ℤ)
    (halve : ∀ x ∈ S, ∃ y ∈ S, x = 2 * y) :
    ∀ x ∈ S, x = 0 := by
  have h (n : ℕ) : ∀ x ∈ S, x.natAbs = n → x = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hzero : x = 0
      · exact hzero
      · obtain ⟨y, hy, hxy⟩ := halve x hx
        have hy0 : y ≠ 0 := by
          intro he
          rw [he, mul_zero] at hxy
          exact hzero hxy
        have ht : x.natAbs = 2 * y.natAbs := by
          rw [hxy, Int.natAbs_mul]; rfl
        have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
        have hlt : y.natAbs < n := by omega
        have yz := ih y.natAbs hlt y hy rfl
        exact (hy0 yz).elim
  intro x hx
  exact h x.natAbs x hx rfl


/-- Integer one-Lipschitz potentials extend from an isometric connected induced
subgraph, without assuming that the ambient graph is connected. -/
theorem extend_from_isometric_induced {V : Type} {G : SimpleGraph V} (C : Finset V)
    (hne : C.Nonempty) (q : V → ℤ)
    (hConn : (G.induce (C : Set V)).Preconnected)
    (hIso : ∀ (a b : (C : Set V)), (G.induce (C : Set V)).dist a b = G.dist a b)
    (hLip : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → |q b - q a| ≤ 1) :
    ∃ q' : V → ℤ,
      (∀ a ∈ C, q' a = q a) ∧ ∀ a b, G.Adj a b → |q' b - q' a| ≤ 1 := by
  let H := G.induce (C : Set V)
  let δ (a b : (C : Set V)) : ℤ := q b - q a
  have lip (a b : (C : Set V)) (hab : H.Adj a b) : |δ a b| ≤ 1 :=
    hLip _ a.property _ b.property hab
  have telescope {a b : (C : Set V)} (p : H.Walk a b) : walkWeight δ p = δ a b := by
    induction p with
    | nil => simp [walkWeight, δ]
    | cons _ _ ih => simp only [walkWeight, ih, δ]; omega
  refine finite_lipschitz_extension C hne q (fun a b => G.dist a b) G.Adj
    (fun a _ => by simp) ?_ ?_
  · intro a ha b hb
    let av : (C : Set V) := ⟨a, ha⟩
    let bv : (C : Set V) := ⟨b, hb⟩
    obtain ⟨p, hp⟩ := (hConn av bv).exists_walk_length_eq_dist
    have h := abs_walkWeight_le δ (K := 1) (by decide) lip p
    rw [telescope p, one_mul, hp, hIso av bv] at h
    have hh := (abs_le.mp h).2
    change q b - q a ≤ (G.dist a b : ℤ) at hh
    omega
  · intro a _ x y hxy
    apply abs_le.mpr
    rcases hxy.diff_dist_adj (u := a) with h | h | h <;> omega


/-- From a one-Lipschitz potential on an isometric cycle, obtain the modular
certificate in the exact shape of the right side of Lemma 4.2 (for an
already chosen signed edge datum β). -/
theorem modular_certificate_of_cycle_potential {V : Type} [DecidableEq V]
    {G : SimpleGraph V} (C : Finset V) {v : V} (p : G.Walk v v)
    (hC : p.support.toFinset = C)
    (hIso : ∀ (a b : (C : Set V)), (G.induce (C : Set V)).dist a b = G.dist a b)
    (N : ℕ) (β : V → V → ℤ) (q : V → ℤ)
    (hβ : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → q b - q a = β a b)
    (hLip : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → |q b - q a| ≤ 1) :
    ∃ c : V → ZMod N,
      (∀ a b, G.Adj a b →
        ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c b - c a = (j : ZMod N)) ∧
      (∀ a ∈ C, ∀ b ∈ C, G.Adj a b → c b - c a = (β a b : ZMod N)) := by
  have hv : v ∈ C := by rw [← hC]; simp
  have hcon : (G.induce (C : Set V)).Preconnected := by
    have hset : (C : Set V) = {x | x ∈ p.support} := by rw [← hC]; ext x; simp
    rw [hset]
    exact p.connected_induce_support.preconnected
  obtain ⟨q', hq, hqLip⟩ := extend_from_isometric_induced C ⟨v, hv⟩ q hcon hIso hLip
  refine ⟨fun a => (q' a : ZMod N), ?_, ?_⟩
  · intro a b h
    refine ⟨q' b - q' a, ?_, by rw [Int.cast_sub]⟩
    have hsmall := abs_le.mp (hqLip a b h)
    have hv3 : q' b - q' a = -1 ∨ q' b - q' a = 0 ∨ q' b - q' a = 1 := by omega
    rcases hv3 with h1 | h1 | h1 <;> rw [h1] <;> simp
  · intro a ha b hb h
    rw [← Int.cast_sub, hq a ha, hq b hb, hβ a ha b hb h]


@[simp] theorem walkWeight_copy {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) {a b a' b' : V} (p : G.Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight d (p.copy ha hb) = walkWeight d p := by
  subst a'; subst b'; simp

/-- A skew edge weighting with zero closed-walk periods is an exact gradient.
Choice of a root per connected component also covers disconnected graphs. -/
theorem exists_integer_potential {V : Type} {G : SimpleGraph V} (d : V → V → ℤ)
    (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hzero : ∀ (a : V) (p : G.Walk a a), walkWeight d p = 0) :
    ∃ q : V → ℤ, ∀ a b, G.Adj a b → q b - q a = d a b := by
  classical
  let root (a : V) : V := (G.connectedComponentMk a).out
  have hr (a : V) : G.Reachable (root a) a := by
    apply SimpleGraph.ConnectedComponent.exact
    exact Quot.out_eq _
  let p (a : V) : G.Walk (root a) a := Classical.choice (hr a)
  refine ⟨fun a => walkWeight d (p a), ?_⟩
  intro a b hab
  have hroot : root a = root b :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hab.reachable)
  have hq : walkWeight d (p b) = walkWeight d ((p a).append hab.toWalk) := by
    have h := walkWeight_path_independent d hs hzero (p b)
      (((p a).append hab.toWalk).copy hroot rfl)
    simpa using h
  change walkWeight d (p b) - walkWeight d (p a) = d a b
  rw [hq, walkWeight_append]
  change walkWeight d (p a) + (d a b + 0) - walkWeight d (p a) = d a b
  omega


/-- Convert a finite cyclic labeling into a skew integer edge weighting, with
zero periods on every closed walk short enough for the modulus. -/
theorem lift_modular_weight {V : Type} {G : SimpleGraph V} {N : ℕ} (hN : 4 < N)
    (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b →
      ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c b - c a = (j : ZMod N)) :
    ∃ d : V → V → ℤ,
      (∀ a b, G.Adj a b → |d a b| ≤ 2) ∧
      (∀ a b, G.Adj a b → (d a b : ZMod N) = c b - c a) ∧
      (∀ a b, G.Adj a b → d b a = -d a b) ∧
      (∀ (a : V) (p : G.Walk a a), 2 * p.length < N → walkWeight d p = 0) := by
  classical
  let d (a b : V) : ℤ := if h : G.Adj a b then Classical.choose (hc a b h) else 0
  have hd (a b : V) (h : G.Adj a b) :
      d a b ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ (d a b : ZMod N) = c b - c a := by
    rw [show d a b = Classical.choose (hc a b h) from dif_pos h]
    exact ⟨(Classical.choose_spec (hc a b h)).1, (Classical.choose_spec (hc a b h)).2.symm⟩
  have habs (a b : V) (h : G.Adj a b) : |d a b| ≤ 2 := by
    have hm := (hd a b h).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact abs_le.mpr (by omega)
  have hcast (a b : V) (h : G.Adj a b) : (d a b : ZMod N) = c b - c a := (hd a b h).2
  refine ⟨d, habs, hcast, ?_, ?_⟩
  · intro a b h
    apply small_representative_unique (K := 2) (N := N) (by omega)
      (habs b a h.symm) (by simpa only [abs_neg] using habs a b h)
    rw [Int.cast_neg, hcast b a h.symm, hcast a b h, neg_sub]
  · intro a p hlen
    exact short_closed_walk_zero d c hcast (K := 2) (by decide) habs p (by omega)


/-- A skew weighting of a forest is an exact integral gradient. -/
theorem exists_integer_potential_of_acyclic {V : Type} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (d : V → V → ℤ)
    (hs : ∀ a b, G.Adj a b → d b a = -d a b) :
    ∃ q : V → ℤ, ∀ a b, G.Adj a b → q b - q a = d a b := by
  classical
  let root (a : V) : V := (G.connectedComponentMk a).out
  have hr (a : V) : G.Reachable (root a) a :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  let p (a : V) : G.Path (root a) a := (Classical.choice (hr a)).toPath
  refine ⟨fun a => walkWeight d (p a).val, ?_⟩
  intro a b hab
  have hroot : root a = root b :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound hab.reachable)
  let pa := (p a).val
  let pb := (p b).val.copy hroot.symm rfl
  have ha : pa.IsPath := (p a).property
  have hb : pb.IsPath := ((p b).val.isPath_copy _ _).mpr (p b).property
  have hwb : walkWeight d pb = walkWeight d (p b).val := walkWeight_copy d _ _ _
  change walkWeight d (p b).val - walkWeight d pa = d a b
  rw [← hwb]
  by_cases h : a ∈ pb.support
  · have heq := hG.path_concat ha hb hab h
    rw [heq, SimpleGraph.Walk.concat_eq_append, walkWeight_append]
    change walkWeight d pa + (d a b + 0) - walkWeight d pa = d a b
    omega
  · have hm := hG.mem_support_of_ne_mem_support_of_adj_of_isPath ha hb hab h
    have heq := hG.path_concat hb ha hab.symm hm
    rw [heq, SimpleGraph.Walk.concat_eq_append, walkWeight_append]
    change walkWeight d pb - (walkWeight d pb + (d b a + 0)) = d a b
    rw [hs a b hab]
    omega


open scoped BigOperators

/-- Darts' signed weights reduced modulo two descend to unoriented pairs. -/
noncomputable def modTwoEdgeWeight {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b) :
    Sym2 V → ZMod 2 := by
  classical
  refine Sym2.lift ⟨fun a b => if G.Adj a b then (d a b : ZMod 2) else 0, ?_⟩
  intro a b
  dsimp only
  by_cases h : G.Adj a b
  · rw [if_pos h, if_pos h.symm, hs a b h, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  · rw [if_neg h, if_neg (fun hn => h hn.symm)]

theorem modTwoEdgeWeight_mk {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (h : G.Adj a b) :
    modTwoEdgeWeight d hs s(a,b) = (d a b : ZMod 2) := by
  classical
  simp [modTwoEdgeWeight, Sym2.lift_mk, h]

/-- Dot product with the unoriented mod-two edge weights. -/
noncomputable def parityEval {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b) :
    (Sym2 V → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ e, x e * modTwoEdgeWeight d hs e
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' z x := by simp [mul_assoc, ← Finset.mul_sum]

/-- The characteristic vector of the edge support, exactly as in the card. -/
noncomputable def edgeIndicator {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (e : Sym2 V) : ZMod 2 := by
  classical
  exact if e ∈ p.edges then 1 else 0

theorem walkWeight_modTwo {V : Type} {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (p : G.Walk a b) :
    (walkWeight d p : ZMod 2) = (p.edges.map (modTwoEdgeWeight d hs)).sum := by
  induction p with
  | nil => simp [walkWeight]
  | cons h _ ih =>
    simp only [walkWeight, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      Int.cast_add, ih, modTwoEdgeWeight_mk d hs h]

/-- For a trail each unsigned edge occurs once, so mod-two summation is
evaluation against the characteristic vector used in the binary cycle span. -/
theorem parityEval_edgeIndicator {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    {a b : V} (p : G.Walk a b) (ht : p.IsTrail) :
    parityEval d hs (edgeIndicator p) = (walkWeight d p : ZMod 2) := by
  classical
  change (∑ e : Sym2 V, edgeIndicator p e * modTwoEdgeWeight d hs e) = _
  rw [walkWeight_modTwo d hs, ← List.sum_toFinset (modTwoEdgeWeight d hs) ht.edges_nodup]
  simp only [edgeIndicator, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp


/-- The vectors of short simple cycles. The span of this set is the one
appearing in the Prove2Me cycle-basis-length definition. -/
def shortVectors {V : Type} (G : SimpleGraph V) (L : ℕ) : Set (Sym2 V → ZMod 2) :=
  {x | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ L ∧ x = edgeIndicator p}

/-- Vanishing of integral periods on short generators implies modular
vanishing on any simple cycle in their binary span. -/
theorem cycle_period_modTwo_eq_zero {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : ℕ)
    (hspan : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G L))
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hz : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L → walkWeight d p = 0)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    (walkWeight d p : ZMod 2) = 0 := by
  have hle : Submodule.span (ZMod 2) (shortVectors G L) ≤ (parityEval d hs).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, c, hc, hlen, rfl⟩
    change edgeIndicator c ∈ (parityEval d hs).ker
    rw [LinearMap.mem_ker, parityEval_edgeIndicator d hs c hc.isTrail, hz v c hc hlen]
    simp
  simpa only [LinearMap.mem_ker, parityEval_edgeIndicator d hs p hp.isTrail] using hle (hspan v p hp)

/-- Signed weight of a walk in a subgraph is unchanged when mapped into the
ambient graph. -/
@[simp] theorem walkWeight_mapLe {V : Type} {F G : SimpleGraph V} (hle : F ≤ G) (d : V → V → ℤ)
    {a b : V} (p : F.Walk a b) : walkWeight d (p.mapLe hle) = walkWeight d p := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa [walkWeight, SimpleGraph.Walk.mapLe] using ih

theorem walkWeight_eq_zero_on_subgraph {V : Type} {F : SimpleGraph V}
    (d : V → V → ℤ) (h : ∀ a b, F.Adj a b → d a b = 0)
    {a b : V} (p : F.Walk a b) : walkWeight d p = 0 := by
  induction p with
  | nil => rfl
  | cons ha _ ih => simp [walkWeight, h _ _ ha, ih]

/-- For a weighting zero on a spanning forest, the fundamental cycle of a
nonforest edge isolates exactly that edge's weight. -/
theorem off_forest_edge_period {V : Type} {F G : SimpleGraph V}
    (hle : F ≤ G) (hr : F.Reachable = G.Reachable)
    (d : V → V → ℤ) (hzero : ∀ a b, F.Adj a b → d a b = 0)
    {a b : V} (hab : G.Adj a b) (hnot : ¬ F.Adj a b) :
    ∃ p : G.Walk a a, p.IsCycle ∧ walkWeight d p = d a b := by
  classical
  have hb : F.Reachable b a := hr ▸ hab.symm.reachable
  let p : F.Path b a := hb.some.toPath
  let p' : G.Walk b a := p.val.mapLe hle
  refine ⟨.cons hab p', ?_, ?_⟩
  · apply (SimpleGraph.Walk.cons_isCycle_iff p' hab).mpr
    refine ⟨(SimpleGraph.Walk.isPath_mapLe (h := hle) (p := p.val)).mpr p.property, ?_⟩
    intro hmem
    have hm : s(a,b) ∈ p.val.edges := by
      change s(a,b) ∈ (p.val.mapLe hle).edges at hmem
      simpa only [SimpleGraph.Walk.edges_mapLe_eq_edges] using hmem
    exact hnot (p.val.adj_of_mem_edges hm)
  · change d a b + walkWeight d p' = d a b
    change d a b + walkWeight d (p.val.mapLe hle) = d a b
    simp [walkWeight_eq_zero_on_subgraph d hzero p.val]


/-- Algebraic form of Lemma 3.3: a skew integral edge weighting with zero
periods on the short generators of the binary cycle space is a gradient.
No assumption on connectivity is needed. -/
theorem exists_integer_potential_of_binary_span
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (L : ℕ)
    (hspan : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G L))
    (d : V → V → ℤ) (hs : ∀ a b, G.Adj a b → d b a = -d a b)
    (hz : ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L → walkWeight d p = 0) :
    ∃ q : V → ℤ, ∀ a b, G.Adj a b → q b - q a = d a b := by
  obtain ⟨F, hFG, hF, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  obtain ⟨q, hq⟩ := exists_integer_potential_of_acyclic hF d (fun a b h => hs a b (hFG h))
  let valid (δ : V → V → ℤ) : Prop :=
    (∀ a b, G.Adj a b → δ b a = -δ a b) ∧
    (∀ a b, F.Adj a b → δ a b = 0) ∧
    (∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L → walkWeight δ p = 0)
  have heven (δ : V → V → ℤ) (hv : valid δ) (a b : V) (hab : G.Adj a b) :
      (2 : ℤ) ∣ δ a b := by
    by_cases h : F.Adj a b
    · rw [hv.2.1 a b h]
      exact dvd_zero 2
    · obtain ⟨p, hp, hw⟩ := off_forest_edge_period hFG hr δ hv.2.1 hab h
      have hm := cycle_period_modTwo_eq_zero L hspan δ hv.1 hv.2.2 p hp
      rw [hw] at hm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (δ a b) 2).mp hm
  let S : Set ℤ := {x | ∃ (δ : V → V → ℤ), valid δ ∧ ∃ a b, G.Adj a b ∧ x = δ a b}
  have hhalve (x : ℤ) (hx : x ∈ S) : ∃ y ∈ S, x = 2 * y := by
    obtain ⟨δ, hv, a, b, hab, hx⟩ := hx
    let e (u v : V) := δ u v / 2
    have hd (u v : V) (huv : G.Adj u v) : δ u v = 2 * e u v := by
      have hh := heven δ hv u v huv
      dsimp [e]
      omega
    have hw {u v : V} (p : G.Walk u v) : walkWeight δ p = 2 * walkWeight e p := by
      induction p with
      | nil => rfl
      | cons huv _ ih => simp only [walkWeight, hd _ _ huv, ih, mul_add]
    have hvalid : valid e := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v huv
        have h1 := hd u v huv
        have h2 := hd v u huv.symm
        have h3 := hv.1 u v huv
        omega
      · intro u v huv
        have h1 := hd u v (hFG huv)
        have h0 := hv.2.1 u v huv
        omega
      · intro v p hp hl
        have h0 := hv.2.2 v p hp hl
        have he := hw p
        omega
    exact ⟨e a b, ⟨e, hvalid, a, b, hab, rfl⟩, hx.trans (hd a b hab)⟩
  let b (a z : V) := d a z - (q z - q a)
  have hb : valid b := by
    refine ⟨?_, ?_, ?_⟩
    · intro a z h
      dsimp [b]
      rw [hs a z h]
      omega
    · intro a z h
      dsimp [b]
      rw [hq a z h, sub_self]
    · have htel {a z : V} (p : G.Walk a z) :
          walkWeight b p = walkWeight d p - (q z - q a) := by
        induction p with
        | nil => simp [walkWeight]
        | cons _ _ ih => simp only [walkWeight, b, ih]; omega
      intro v p hp hl
      rw [htel p, hz v p hp hl, sub_self, sub_self]
  refine ⟨q, fun a z haz => ?_⟩
  have h0 : b a z = 0 :=
    integer_periods_zero_of_halving S hhalve _ ⟨b, hb, a, z, haz, rfl⟩
  dsimp [b] at h0
  omega


/-- Cycles of unrestricted length, using the same edge characteristic
vectors as the short generators. -/
def allCycleVectors {V : Type} (G : SimpleGraph V) : Set (Sym2 V → ZMod 2) :=
  {x | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ x = edgeIndicator p}

theorem shortest_spanning_length_attained {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    let L := sInf {L | Submodule.span (ZMod 2) (shortVectors G L) =
      Submodule.span (ZMod 2) (allCycleVectors G)}
    Submodule.span (ZMod 2) (shortVectors G L) = Submodule.span (ZMod 2) (allCycleVectors G) := by
  let S : Set ℕ := {L | Submodule.span (ZMod 2) (shortVectors G L) =
    Submodule.span (ZMod 2) (allCycleVectors G)}
  have heq : shortVectors G (Fintype.card (Sym2 V)) = allCycleVectors G := by
    ext x
    constructor
    · rintro ⟨v, p, hp, _, hvec⟩
      exact ⟨v, p, hp, hvec⟩
    · rintro ⟨v, p, hp, hvec⟩
      refine ⟨v, p, hp, ?_, hvec⟩
      rw [← p.length_edges]
      exact hp.isTrail.edges_nodup.length_le_card
  have hm : Fintype.card (Sym2 V) ∈ S := by
    change Submodule.span (ZMod 2) _ = Submodule.span (ZMod 2) _
    rw [heq]
  exact Nat.sInf_mem ⟨_, hm⟩

/-- Recover prescribed integer edge differences from a modular labeling. The
parameter L is only required to have all cycles in the span of its short
cycles, exactly the property that is attained by the formal cbl definition. -/
theorem integer_potential_of_modular_certificate {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Finset V) (L N : ℕ)
    (hN : 4 < N) (hL : 2 * L < N)
    (hspan : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G L))
    (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b →
      ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c b - c a = (j : ZMod N))
    (β : V → V → ℤ)
    (hβsmall : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → |β a b| ≤ 2)
    (hβ : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → c b - c a = (β a b : ZMod N)) :
    ∃ q : V → ℤ, ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → q b - q a = β a b := by
  obtain ⟨d, habs, hcast, hskew, hz⟩ := lift_modular_weight hN c hc
  obtain ⟨q, hq⟩ := exists_integer_potential_of_binary_span L hspan d hskew
    (fun v p _ hp => hz v p (by omega))
  refine ⟨q, ?_⟩
  intro a ha b hb h
  rw [hq a b h]
  exact small_representative_unique (N := N) (K := 2) (by omega) (habs a b h)
    (hβsmall a ha b hb h) ((hcast a b h).trans (hβ a ha b hb h))

end FPTFoundation.Metric42

end

section

set_option autoImplicit false

namespace MetricMSO.SPSyntax

open FPTFoundation.Metric42

/-- The whole-graph integer lift underlying the shortest-path certificate.
It preserves the actual bounded adjacent differences, not merely congruences. -/
theorem integral_lift_of_cyclic_unit_weights {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : ℕ} (hN : 3 ≤ N) (hG : cbl G < N)
    (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b →
      ∃ j : ℤ, |j| ≤ 1 ∧ c b - c a = (j : ZMod N)) :
    ∃ q : V → ℤ,
      (∀ a b, G.Adj a b → |q b - q a| ≤ 1) ∧
      (∀ a b, G.Adj a b → ((q b - q a : ℤ) : ZMod N) = c b - c a) ∧
      (∀ a b, G.Adj a b → c b - c a = 1 → q b - q a = 1) := by
  classical
  let d (a b : V) : ℤ := if h : G.Adj a b then Classical.choose (hc a b h) else 0
  have hd (a b : V) (h : G.Adj a b) :
      |d a b| ≤ 1 ∧ (d a b : ZMod N) = c b - c a := by
    rw [show d a b = Classical.choose (hc a b h) from dif_pos h]
    exact ⟨(Classical.choose_spec (hc a b h)).1, (Classical.choose_spec (hc a b h)).2.symm⟩
  have habs (a b : V) (h : G.Adj a b) : |d a b| ≤ 1 := (hd a b h).1
  have hcast (a b : V) (h : G.Adj a b) : (d a b : ZMod N) = c b - c a := (hd a b h).2
  have hskew (a b : V) (h : G.Adj a b) : d b a = -d a b := by
    apply small_representative_unique (K := 1) (N := N) (by omega)
      (habs b a h.symm) (by simpa only [abs_neg] using habs a b h)
    rw [Int.cast_neg, hcast b a h.symm, hcast a b h, neg_sub]
  have hsp : Submodule.span (ZMod 2) (shortVectors G (cbl G)) =
      Submodule.span (ZMod 2) (allCycleVectors G) :=
    shortest_spanning_length_attained G
  have hspan (a : V) (p : G.Walk a a) (hp : p.IsCycle) :
      edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G (cbl G)) := by
    rw [hsp]
    exact Submodule.subset_span ⟨a, p, hp, rfl⟩
  obtain ⟨q, hq⟩ := exists_integer_potential_of_binary_span (cbl G) hspan d hskew
    (fun v p _ hp => short_closed_walk_zero d c hcast (K := 1) (by decide) habs p (by omega))
  refine ⟨q, fun a b h => hq a b h ▸ habs a b h, fun a b h => ?_, fun a b h hOne => ?_⟩
  · rw [hq a b h, hcast a b h]
  · rw [hq a b h]
    apply small_representative_unique (K := 1) (N := N) (by omega)
      (habs a b h) (by decide)
    rw [hcast a b h, hOne, Int.cast_one]


private theorem walkWeight_gradient {V : Type} {G : SimpleGraph V}
    (q : V → ℤ) {a b : V} (p : G.Walk a b) :
    walkWeight (fun a b => q b - q a) p = q b - q a := by
  induction p with
  | nil => simp [walkWeight]
  | cons _ _ ih => simp only [walkWeight, ih]; omega

private theorem walkWeight_of_unit_darts {V : Type} {G : SimpleGraph V}
    (q : V → ℤ) {a b : V} (p : G.Walk a b)
    (h : ∀ d ∈ p.darts, q d.snd - q d.fst = 1) :
    walkWeight (fun a b => q b - q a) p = p.length := by
  induction p with
  | nil => rfl
  | @cons a b v hab t ih =>
    have he : q b - q a = 1 := h ⟨(a, b), hab⟩ (by simp)
    have ht : ∀ d ∈ t.darts, q d.snd - q d.fst = 1 := fun d hd => h d (by simp [hd])
    simp only [walkWeight, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, he, ih ht]
    omega

/-- Entire graph-theoretic soundness step of the finite cyclic certificate:
a walk along whose darts the modular labels increase by one is shortest. -/
theorem shortest_of_cyclic_unit_weights {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : ℕ} (hN : 3 ≤ N) (hG : cbl G < N)
    (c : V → ZMod N)
    (hc : ∀ a b, G.Adj a b →
      ∃ j : ℤ, |j| ≤ 1 ∧ c b - c a = (j : ZMod N))
    {a b : V} (p : G.Walk a b)
    (hinc : ∀ e ∈ p.darts, c e.snd - c e.fst = 1) :
    p.length = G.dist a b := by
  obtain ⟨q, hq, _, hqone⟩ := integral_lift_of_cyclic_unit_weights hN hG c hc
  have hs := walkWeight_of_unit_darts q p (fun e he => hqone _ _ e.adj (hinc e he))
  rw [walkWeight_gradient q p] at hs
  obtain ⟨pmin, hpmin⟩ := (show G.Reachable a b from ⟨p⟩).exists_walk_length_eq_dist
  have hl := abs_walkWeight_le (fun u v => q v - q u) (K := 1) (by decide) hq pmin
  rw [walkWeight_gradient q pmin, hs, hpmin, one_mul] at hl
  have hle : p.length ≤ G.dist a b := by
    have hle' := (abs_le.mp hl).2
    exact Int.ofNat_le.mp hle'
  exact hle.antisymm (G.dist_le p)


/-- Completeness: reduce source distances modulo N. All adjacent differences
have a unit representative, and the labels increase by one along every
dart of a shortest walk. -/
theorem distance_label_certificate {V : Type} {G : SimpleGraph V} {N : ℕ}
    {a b : V} (p : G.Walk a b) (hshort : p.length = G.dist a b) :
    let c : V → ZMod N := fun v => (G.dist a v : ZMod N)
    (∀ x y, G.Adj x y →
      ∃ j : ℤ, |j| ≤ 1 ∧ c y - c x = (j : ZMod N)) ∧
    (∀ e ∈ p.darts, c e.snd - c e.fst = 1) := by
  dsimp only
  constructor
  · intro x y hxy
    refine ⟨(G.dist a y : ℤ) - (G.dist a x : ℤ), ?_, by simp⟩
    apply abs_le.mpr
    rcases hxy.diff_dist_adj (u := a) with h | h | h <;> omega
  · intro e he
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
    have hin : i < p.length := by rwa [p.length_darts] at hi
    have hd (k : ℕ) (hk : k ≤ p.length) : G.dist a (p.getVert k) = k := by
      rw [← G.length_eq_dist_of_subwalk hshort (p.isSubwalk_take k), p.take_length, inf_eq_left.mpr hk]
    rw [← heq, SimpleGraph.Walk.darts_getElem_eq_getVert]
    change (G.dist a (p.getVert (i+1)) : ZMod N) - (G.dist a (p.getVert i) : ZMod N) = 1
    simp [hd i (by omega), hd (i+1) (by omega)]

end MetricMSO.SPSyntax

end

section

set_option autoImplicit false

namespace MetricMSO.SPSyntax

open SimpleGraph

/-- At most one neighbor, in the witness form convenient for MSO semantics. -/
def atMostOneNeighbor {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b, G.Adj v a → G.Adj v b → a = b

/-- Once two distinct neighbors have been found, all neighbors are among them. -/
def atMostTwoNeighbors {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b z, G.Adj v a → G.Adj v b → G.Adj v z → a ≠ b → z = a ∨ z = b

/-- Any simple path from the designated endpoints exhausts all edges
incident to its vertices if the ambient degrees are bounded by the
corresponding path degrees. This part does not require connectivity. -/
theorem path_uses_incident_edges {V : Type} {G : SimpleGraph V} {s t : V} (hst : s ≠ t)
    (hs : atMostOneNeighbor G s) (ht : atMostOneNeighbor G t)
    (hi : ∀ v, v ≠ s → v ≠ t → atMostTwoNeighbors G v)
    (p : G.Walk s t) (hp : p.IsPath) :
    ∀ x ∈ p.support, ∀ y, G.Adj x y → s(x,y) ∈ p.edges := by
  have hlen : 0 < p.length := by
    by_contra hh
    have hz : p.length = 0 := by omega
    exact hst (by simpa [hz] using p.getVert_length)
  intro x hx y hxy
  obtain ⟨i, hiEq, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  subst x
  rw [p.mk_mem_edges_iff_exists]
  by_cases h0 : i = 0
  · subst i
    have ha := p.adj_getVert_succ hlen
    have hy : p.getVert 1 = y := hs _ _ (by simpa using ha) (by simpa using hxy)
    exact ⟨0, hlen, by simp only [Nat.zero_add, hy]⟩
  · by_cases hEnd : i = p.length
    · subst i
      let k := p.length - 1
      have hk : k < p.length := by dsimp [k]; omega
      have hk1 : k + 1 = p.length := by dsimp [k]; omega
      have ha : G.Adj t (p.getVert k) := by
        have ha' := (p.adj_getVert_succ hk).symm
        simpa only [hk1, p.getVert_length] using ha'
      have hy : p.getVert k = y := ht _ _ ha (by simpa using hxy)
      exact ⟨k, hk, by rw [hy, hk1, p.getVert_length, Sym2.eq_swap]⟩
    · let k := i - 1
      have hk1 : k + 1 = i := by dsimp [k]; omega
      have hilt : i < p.length := by omega
      have hklt : k < p.length := by dsimp [k]; omega
      have hxS : p.getVert i ≠ s := fun h => h0 ((hp.getVert_eq_start_iff hile).mp h)
      have hxT : p.getVert i ≠ t := fun h => hEnd ((hp.getVert_eq_end_iff hile).mp h)
      have hprev : G.Adj (p.getVert i) (p.getVert k) := by
        simpa only [hk1] using (p.adj_getVert_succ hklt).symm
      have hnext := p.adj_getVert_succ hilt
      have hne : p.getVert k ≠ p.getVert (i+1) := by
        intro h
        have hi' := hp.getVert_injOn (show k ≤ p.length by omega)
          (show i+1 ≤ p.length by omega) h
        omega
      rcases hi _ hxS hxT _ _ _ hprev hnext hxy hne with he | he
      · exact ⟨k, hklt, by rw [he, hk1, Sym2.eq_swap]⟩
      · exact ⟨i, hilt, by rw [he]⟩

/-- A connected graph with the path degree bounds is the chosen endpoint
path, in both support and edges. -/
theorem exists_spanning_path_of_degree_bounds {V : Type} {G : SimpleGraph V} {s t : V}
    (hconn : G.Preconnected) (hst : s ≠ t)
    (hs : atMostOneNeighbor G s) (ht : atMostOneNeighbor G t)
    (hi : ∀ v, v ≠ s → v ≠ t → atMostTwoNeighbors G v) :
    ∃ p : G.Walk s t, p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      ∀ a b, G.Adj a b → s(a,b) ∈ p.edges := by
  obtain ⟨p, hp, _⟩ := (hconn s t).exists_path_of_dist
  have hEdge := path_uses_incident_edges hst hs ht hi p hp
  have hClosed (x y : V) (hx : x ∈ p.support) (hxy : G.Adj x y) : y ∈ p.support :=
    (p.mem_support_of_mem_edges (hEdge x hx y hxy)) (by simp)
  have hAll (v : V) : v ∈ p.support := by
    have hr := (G.reachable_iff_reflTransGen s v).mp (hconn s v)
    induction hr with
    | refl => exact p.start_mem_support
    | tail _ h ih => exact hClosed _ _ ih h
  exact ⟨p, hp, hAll, fun a b h => hEdge a (hAll a) b h⟩


/-- The connectivity test used by the MSO builder, as a pure graph predicate. -/
def CutConnected {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ Y : Finset V, Y ⊆ C → Y.Nonempty → (∃ y ∈ C, y ∉ Y) →
    ∃ x ∈ Y, ∃ y ∈ C, y ∉ Y ∧ G.Adj x y

private theorem walk_crosses_set {V : Type} {G : SimpleGraph V} (Y : Set V)
    {a b : V} (p : G.Walk a b) (ha : a ∈ Y) (hb : b ∉ Y) :
    ∃ x ∈ Y, ∃ y ∉ Y, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a x b hax q ih =>
    by_cases hx : x ∈ Y
    · exact ih hx hb
    · exact ⟨a, ha, x, hx, hax⟩

/-- The finite cut characterization of preconnected induced graphs. -/
theorem cutConnected_iff_preconnected_induced {V : Type} {G : SimpleGraph V} (C : Finset V) :
    CutConnected G C ↔ (G.induce (C : Set V)).Preconnected := by
  classical
  let H := G.induce (C : Set V)
  constructor
  · intro h a b
    by_contra hb
    let Y := C.filter (fun v => ∃ hv : v ∈ C, H.Reachable a ⟨v, hv⟩)
    have haY : (a : V) ∈ Y := Finset.mem_filter.mpr ⟨a.property, a.property, ⟨.nil⟩⟩
    have hbY : (b : V) ∉ Y := by
      intro hy
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hy
      exact hb hr
    obtain ⟨x, hx, y, hy, hnot, hxy⟩ :=
      h Y (Finset.filter_subset _ _) ⟨a, haY⟩ ⟨b, b.property, hbY⟩
    obtain ⟨_, hxc, hxr⟩ := Finset.mem_filter.mp hx
    exact hnot (Finset.mem_filter.mpr
      ⟨hy, hy, hxr.trans (show H.Adj ⟨x, hxc⟩ ⟨y, hy⟩ from hxy).reachable⟩)
  · intro h Y hsub hY
    rintro ⟨b, hb, hnot⟩
    obtain ⟨a, ha⟩ := hY
    obtain ⟨p⟩ := h ⟨a, hsub ha⟩ ⟨b, hb⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := walk_crosses_set (G := H)
      {x : (C : Set V) | (x : V) ∈ Y} p ha hnot
    exact ⟨x, hx, y, y.property, hy, hxy⟩

/-- Pure graph bridge for the nondegenerate Path formula, directly from
the finite cut condition and the neighbor witnesses inside the vertex set. -/
theorem induced_path_of_cut_and_degree_bounds {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {s t : V}
    (hst : s ≠ t) (hsc : s ∈ C) (htc : t ∈ C)
    (hconn : CutConnected G C)
    (hs : atMostOneNeighbor (G.induce (C : Set V)) ⟨s, hsc⟩)
    (ht : atMostOneNeighbor (G.induce (C : Set V)) ⟨t, htc⟩)
    (hm : ∀ v : (C : Set V), (v : V) ≠ s → (v : V) ≠ t →
      atMostTwoNeighbors (G.induce (C : Set V)) v) :
    ∃ p : G.Walk s t, p.IsPath ∧ p.support.toFinset = C ∧
      ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∈ p.edges := by
  let H := G.induce (C : Set V)
  let S : (C : Set V) := ⟨s, hsc⟩
  let T : (C : Set V) := ⟨t, htc⟩
  have hST : S ≠ T := fun h => hst (congrArg Subtype.val h)
  have hc : H.Preconnected := (cutConnected_iff_preconnected_induced C).mp hconn
  have hm' : ∀ v : (C : Set V), v ≠ S → v ≠ T → atMostTwoNeighbors H v :=
    fun v h1 h2 => hm v (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))
  obtain ⟨p, hp, hpAll, hpE⟩ := exists_spanning_path_of_degree_bounds hc hST hs ht hm'
  let emb := Embedding.induce (G := G) (C : Set V)
  let q : G.Walk s t := p.map emb.toHom
  refine ⟨q, hp.map emb.injective, ?_, ?_⟩
  · ext v
    change v ∈ (p.map emb.toHom).support.toFinset ↔ v ∈ C
    rw [List.mem_toFinset, p.support_map]
    constructor
    · intro hv
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact a.property
    · intro hv
      exact List.mem_map.mpr ⟨⟨v, hv⟩, hpAll ⟨v, hv⟩, rfl⟩
  · intro x hx y hy hxy
    change s(x,y) ∈ (p.map emb.toHom).edges
    rw [p.edges_map]
    exact List.mem_map.mpr ⟨s((⟨x, hx⟩ : (C : Set V)), (⟨y, hy⟩ : (C : Set V))),
      hpE ⟨x, hx⟩ ⟨y, hy⟩ hxy, by simp [emb]⟩


/-- The exact degree predicates appearing in the walk-free MSO specification. -/
def ExactlyOneIn {V : Type} (G : SimpleGraph V) (C : Finset V) (x : V) : Prop :=
  ∃ a ∈ C, G.Adj x a ∧ ∀ y ∈ C, G.Adj x y → y = a

def ExactlyTwoIn {V : Type} (G : SimpleGraph V) (C : Finset V) (x : V) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧
    ∀ y ∈ C, G.Adj x y → y = a ∨ y = b

/-- Locate an edge of an induced path relative to a given walk vertex:
the opposite endpoint is the predecessor or the successor. -/
theorem path_edge_has_neighbor_index {V : Type} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length)
    {y : V} (hye : s(p.getVert i, y) ∈ p.edges) :
    (0 < i ∧ y = p.getVert (i-1)) ∨ (i < p.length ∧ y = p.getVert (i+1)) := by
  obtain ⟨k, hk, he⟩ := p.mk_mem_edges_iff_exists.mp hye
  rcases (Sym2.mk_eq_mk_iff (p := (p.getVert k, p.getVert (k+1)))
    (q := (p.getVert i, y))).mp he with h | h
  · obtain ⟨hki, hy⟩ := Prod.mk.inj h
    have heq : k = i := hp.getVert_injOn (show k ≤ p.length by omega) hi hki
    exact Or.inr ⟨by omega, by simpa only [heq] using hy.symm⟩
  · obtain ⟨hy, hki⟩ := Prod.mk.inj h
    have heq : k + 1 = i := hp.getVert_injOn (show k+1 ≤ p.length by omega) hi hki
    exact Or.inl ⟨by omega, by rw [show i-1 = k by omega]; exact hy.symm⟩

/-- An induced simple path gives the finite cut and exact degree specification. -/
theorem cut_and_exact_degrees_of_induced_path {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {s t : V}
    (hst : s ≠ t) (p : G.Walk s t) (hp : p.IsPath) (hC : p.support.toFinset = C)
    (he : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∈ p.edges) :
    s ∈ C ∧ t ∈ C ∧ CutConnected G C ∧ ExactlyOneIn G C s ∧ ExactlyOneIn G C t ∧
      ∀ x ∈ C, x ≠ s → x ≠ t → ExactlyTwoIn G C x := by
  have hsc : s ∈ C := hC ▸ List.mem_toFinset.mpr p.start_mem_support
  have htc : t ∈ C := hC ▸ List.mem_toFinset.mpr p.end_mem_support
  have hpos : 0 < p.length := by
    by_contra hh
    have hz : p.length = 0 := by omega
    exact hst (by simpa [hz] using p.getVert_length)
  have hsupp (i : ℕ) : p.getVert i ∈ C := hC ▸ List.mem_toFinset.mpr (p.getVert_mem_support i)
  have hpre : (G.induce (C : Set V)).Preconnected := by
    have hset : (C : Set V) = {x | x ∈ p.support} := by rw [← hC]; ext x; simp
    rw [hset]
    exact p.connected_induce_support.preconnected
  have hindex (i : ℕ) (hi : i ≤ p.length) (y : V) (hy : y ∈ C) (h : G.Adj (p.getVert i) y) :
      (0 < i ∧ y = p.getVert (i-1)) ∨ (i < p.length ∧ y = p.getVert (i+1)) :=
    path_edge_has_neighbor_index p hp hi (he _ (hsupp i) _ hy h)
  refine ⟨hsc, htc, (cutConnected_iff_preconnected_induced C).mpr hpre, ?_, ?_, ?_⟩
  · refine ⟨p.getVert 1, hsupp 1, by simpa using p.adj_getVert_succ hpos, ?_⟩
    intro y hy hadj
    rcases hindex 0 (Nat.zero_le _) y hy (by simpa using hadj) with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  · let k := p.length - 1
    have hk : k < p.length := by dsimp [k]; omega
    have hk1 : k + 1 = p.length := by dsimp [k]; omega
    refine ⟨p.getVert k, hsupp k, ?_, ?_⟩
    · simpa only [hk1, p.getVert_length] using (p.adj_getVert_succ hk).symm
    · intro y hy hadj
      rcases hindex p.length le_rfl y hy (by simpa using hadj) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
  · intro x hx hxs hxt
    have hmem : x ∈ p.support := List.mem_toFinset.mp (hC.symm ▸ hx)
    obtain ⟨i, hin, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    have hip : 0 < i := by
      by_contra hh
      have hz : i = 0 := by omega
      exact hxs (by rw [← hin, hz, p.getVert_zero])
    have hil : i < p.length :=
      lt_of_le_of_ne hi (fun h => hxt (by rw [← hin, h, p.getVert_length]))
    subst x
    let k := i-1
    have hk1 : k+1 = i := by dsimp [k]; omega
    have hk : k < p.length := by dsimp [k]; omega
    have hne : p.getVert k ≠ p.getVert (i+1) := by
      intro h
      have heq := hp.getVert_injOn (show k ≤ p.length by omega)
        (show i+1 ≤ p.length by omega) h
      omega
    refine ⟨p.getVert k, hsupp k, p.getVert (i+1), hsupp (i+1), hne, ?_, p.adj_getVert_succ hil, ?_⟩
    · simpa only [hk1] using (p.adj_getVert_succ hk).symm
    · intro y hy hadj
      rcases hindex i hi y hy hadj with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h


/-- An iff suitable for plugging in decoded MSO quantifiers. The stationary
case s=t is handled separately by the formula and is intentionally excluded. -/
theorem cut_degree_iff_induced_path {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {s t : V} (hst : s ≠ t) :
    (s ∈ C ∧ t ∈ C ∧ CutConnected G C ∧ ExactlyOneIn G C s ∧ ExactlyOneIn G C t ∧
      ∀ x ∈ C, x ≠ s → x ≠ t → ExactlyTwoIn G C x) ↔
    (∃ p : G.Walk s t, p.IsPath ∧ p.support.toFinset = C ∧
      ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∈ p.edges) := by
  constructor
  · rintro ⟨hsc, htc, hc, hs, ht, hm⟩
    have hone (x : V) (hx : x ∈ C) (h : ExactlyOneIn G C x) :
        atMostOneNeighbor (G.induce (C : Set V)) ⟨x, hx⟩ := by
      obtain ⟨y, _, _, hall⟩ := h
      intro a b ha hb
      exact Subtype.ext ((hall a a.property ha).trans (hall b b.property hb).symm)
    have htwo (x : (C : Set V)) (h : ExactlyTwoIn G C x) :
        atMostTwoNeighbors (G.induce (C : Set V)) x := by
      obtain ⟨a, _, b, _, _, _, _, hall⟩ := h
      intro y z w hy hz hw hne
      have hne' : (y : V) ≠ z := fun h => hne (Subtype.ext h)
      have hy' := hall y y.property hy
      have hz' := hall z z.property hz
      have hw' := hall w w.property hw
      have hout : (w : V) = y ∨ (w : V) = z := by grind
      exact hout.imp Subtype.ext Subtype.ext
    exact induced_path_of_cut_and_degree_bounds hst hsc htc hc (hone s hsc hs) (hone t htc ht)
      (fun v hvs hvt => htwo v (hm v v.property hvs hvt))
  · rintro ⟨p, hp, hC, he⟩
    exact cut_and_exact_degrees_of_induced_path hst p hp hC he


/-- Orientation via successor labels agrees with advancement on every dart
of an induced path, provided two successor steps never return to the same
label. The condition holds for cyclic successor modulo N ≥ 3. -/
theorem path_orient_iff_darts {V A : Type} [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {s t : V}
    (p : G.Walk s t) (hp : p.IsPath) (hC : p.support.toFinset = C)
    (he : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∈ p.edges)
    (next : A → A) (hNoTwo : ∀ a, next (next a) ≠ a) (lab : V → A) :
    (∀ x ∈ C, x ≠ t → ∃ y ∈ C, G.Adj x y ∧ lab y = next (lab x)) ↔
      (∀ e ∈ p.darts, lab e.snd = next (lab e.fst)) := by
  have hSupp (i : ℕ) : p.getVert i ∈ C :=
    hC ▸ List.mem_toFinset.mpr (p.getVert_mem_support i)
  constructor
  · intro h
    have hStep (i : ℕ) (hi : i < p.length) :
        lab (p.getVert (i+1)) = next (lab (p.getVert i)) := by
      induction i with
      | zero =>
        have hxt : p.getVert 0 ≠ t :=
          fun h => (Nat.ne_of_lt hi) ((hp.getVert_eq_end_iff hi.le).mp h)
        obtain ⟨y, hy, hxy, hyl⟩ := h _ (hSupp 0) hxt
        rcases path_edge_has_neighbor_index p hp hi.le (he _ (hSupp 0) _ hy hxy) with
          ⟨hbad, _⟩ | ⟨_, hgood⟩
        · exact (Nat.lt_irrefl 0 hbad).elim
        · rwa [hgood] at hyl
      | succ i ih =>
        have hxt : p.getVert (i+1) ≠ t :=
          fun h => (Nat.ne_of_lt hi) ((hp.getVert_eq_end_iff hi.le).mp h)
        obtain ⟨y, hy, hxy, hyl⟩ := h _ (hSupp (i+1)) hxt
        rcases path_edge_has_neighbor_index p hp hi.le (he _ (hSupp (i+1)) _ hy hxy) with
          ⟨_, hbad⟩ | ⟨_, hgood⟩
        · rw [hbad, Nat.add_sub_cancel, ih (by omega)] at hyl
          exact (hNoTwo _ hyl.symm).elim
        · rwa [hgood] at hyl
    intro e hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    have hil : i < p.length := by rwa [p.length_darts] at hi
    rw [← heq, Walk.darts_getElem_eq_getVert]
    exact hStep i hil
  · intro h x hx hxt
    have hmem : x ∈ p.support := List.mem_toFinset.mp (hC.symm ▸ hx)
    obtain ⟨i, hin, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
    have hil : i < p.length :=
      lt_of_le_of_ne hi (fun heq => hxt (by rw [← hin, heq, p.getVert_length]))
    have hi' : i < p.darts.length := by rwa [p.length_darts]
    have hstep := h p.darts[i] (List.getElem_mem hi')
    rw [Walk.darts_getElem_eq_getVert] at hstep
    subst x
    exact ⟨p.getVert (i+1), hSupp _, p.adj_getVert_succ hil, hstep⟩

end MetricMSO.SPSyntax


end

section

set_option autoImplicit false

namespace MetricMSO.SPSyntax
open SimpleGraph

/-- Consecutive residues on a cycle of order at least three cannot form a two-cycle. -/
theorem zmod_succ_no_two {M : ℕ} (hM : 3 ≤ M) (i : ZMod M) :
    i + 1 + 1 ≠ i := by
  intro hh
  have hh' : i + (2 : ZMod M) = i + 0 := by simpa [← one_add_one_eq_two, ← add_assoc] using hh
  have hz : (2 : ZMod M) = 0 := add_left_cancel hh'
  have hv := congrArg ZMod.val hz
  rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,
    ZMod.val_natCast_of_lt (by omega : 2 < M), ZMod.val_zero] at hv
  omega

/-- Algebraic color criterion suitable for the MSO witness, exposing only local hypotheses. -/
def UnitColorCertificate {V : Type} (G : SimpleGraph V) (C : Finset V)
    (t : V) (M : ℕ) : Prop :=
  ∃ c : V → ZMod M,
    (∀ x y, G.Adj x y → ∃ j : ℤ, |j| ≤ 1 ∧ c y - c x = (j : ZMod M)) ∧
    (∀ x : V, (x ∈ C ∧ x ≠ t) → ∃ y : V, y ∈ C ∧ G.Adj x y ∧ c y - c x = 1)

/-- Exact graph/algebra bridge for the nonsingleton shortest-path certificate. -/
theorem cut_degree_color_iff_shortest {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {s t : V} {M : ℕ}
    (hst : s ≠ t) (hM : 3 ≤ M) (hG : cbl G < M) :
    ((s ∈ C ∧ t ∈ C ∧ CutConnected G C ∧ ExactlyOneIn G C s ∧ ExactlyOneIn G C t ∧
      (∀ x ∈ C, x ≠ s → x ≠ t → ExactlyTwoIn G C x)) ∧ UnitColorCertificate G C t M) ↔
    (∃ p : G.Walk s t, p.IsPath ∧ p.support.toFinset = C ∧
      (∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∈ p.edges) ∧ p.length = G.dist s t) := by
  constructor
  · rintro ⟨hshape, c, hunit, hlocal⟩
    obtain ⟨p,hp,hC,he⟩ := (cut_degree_iff_induced_path hst).mp hshape
    have hdir := (path_orient_iff_darts p hp hC he (fun a : ZMod M => a+1)
      (zmod_succ_no_two hM) c).mp (by
        intro x hx hxt
        obtain ⟨y,hy,hxy,hh⟩ := hlocal x ⟨hx,hxt⟩
        exact ⟨y,hy,hxy,(sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)⟩)
    exact ⟨p,hp,hC,he,shortest_of_cyclic_unit_weights hM hG c hunit p (by
      intro e he'
      exact sub_eq_iff_eq_add.mpr ((hdir e he').trans (add_comm _ _)))⟩
  · rintro ⟨p,hp,hC,he,hshort⟩
    refine ⟨(cut_degree_iff_induced_path hst).mpr ⟨p,hp,hC,he⟩, ?_⟩
    let c : V → ZMod M := fun x => (G.dist s x : ZMod M)
    have hh := distance_label_certificate (N := M) p hshort
    refine ⟨c,hh.1,?_⟩
    intro x hx
    obtain ⟨y,hy,hxy,hnext⟩ :=
      (path_orient_iff_darts p hp hC he (fun a : ZMod M => a+1)
        (zmod_succ_no_two hM) c).mpr (by intro e he'; exact (sub_eq_iff_eq_add.mp (hh.2 e he')).trans (add_comm _ _)) x hx.1 hx.2
    exact ⟨y,hy,hxy,sub_eq_iff_eq_add.mpr (hnext.trans (add_comm _ _))⟩

/-- Constant coloring supplies all modular witnesses for a singleton branch. -/
theorem unitColorCertificate_singleton {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (s : V) (M : ℕ) :
    UnitColorCertificate G {s} s M := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro _ _ _
    exact ⟨0, by simp, by simp⟩
  · rintro x ⟨hx,hne⟩
    exact (hne (Finset.mem_singleton.mp hx)).elim


/-- An edge induced by a shortest walk's vertex set is actually traversed. -/
theorem shortest_uses_induced_edges {V : Type} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (hshort : p.length = G.dist s t) :
    ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x,y) ∈ p.edges := by
  have hd (i : ℕ) (hi : i ≤ p.length) : G.dist s (p.getVert i) = i := by
    rw [← G.length_eq_dist_of_subwalk hshort (p.isSubwalk_take i),
      p.take_length, inf_eq_left.mpr hi]
  intro x hx y hy hxy
  obtain ⟨i, hi, hix⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, hj, hjy⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  subst x
  subst y
  have hdif := hxy.diff_dist_adj (u := s)
  rw [hd i hix, hd j hjy] at hdif
  have hij : i ≠ j := fun h => hxy.ne (congrArg p.getVert h)
  rw [p.mk_mem_edges_iff_exists]
  by_cases h : i < j
  · have h' : i + 1 = j := by omega
    exact ⟨i, by omega, by rw [h']⟩
  · have h' : j + 1 = i := by omega
    exact ⟨j, by omega, by rw [h', Sym2.eq_swap]⟩

/-- Singleton or nondegenerate path shape plus local cyclic coloring is exactly
the existence of a shortest walk with the specified vertex set. -/
theorem singleton_or_cut_degree_color_iff_shortest {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {s t : V} {M : ℕ}
    (hM : 3 ≤ M) (hG : cbl G < M) :
    (((s = t ∧ C = {s}) ∨ (s ≠ t ∧ s ∈ C ∧ t ∈ C ∧ CutConnected G C ∧ ExactlyOneIn G C s ∧
      ExactlyOneIn G C t ∧ (∀ x ∈ C, x ≠ s → x ≠ t → ExactlyTwoIn G C x))) ∧
      UnitColorCertificate G C t M) ↔
    (∃ p : G.Walk s t, p.support.toFinset = C ∧ p.length = G.dist s t) := by
  constructor
  · rintro ⟨⟨rfl,rfl⟩ | ⟨hst,hshape⟩,hc⟩
    · exact ⟨Walk.nil, by simp, by simp⟩
    · obtain ⟨p,_,hC,_,hshort⟩ := (cut_degree_color_iff_shortest hst hM hG).mp ⟨hshape,hc⟩
      exact ⟨p,hC,hshort⟩
  · rintro ⟨p,hC,hshort⟩
    by_cases hst : s = t
    · subst t
      have hn : p.length = 0 := by simpa using hshort
      have hp : p = Walk.nil := Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hn)
      subst p
      obtain rfl : C = {s} := by simpa using hC.symm
      exact ⟨Or.inl ⟨rfl,rfl⟩,unitColorCertificate_singleton G s M⟩
    · have he : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → s(x,y) ∈ p.edges := by
        rw [← hC]
        simpa only [List.mem_toFinset] using shortest_uses_induced_edges p hshort
      obtain ⟨hshape,hc⟩ := (cut_degree_color_iff_shortest hst hM hG).mpr
        ⟨p,p.isPath_of_length_eq_dist hshort,hC,he,hshort⟩
      exact ⟨Or.inr ⟨hst,hshape⟩,hc⟩

end MetricMSO.SPSyntax

end

section

namespace MetricMSO.Builder

/-- Evaluate a builder at the sizes of the environment in which it is read. -/
def Holds (I : Instance) (ρ : Env I.n) (b : Builder) : Prop :=
  Sat I ρ (b (ρ.v.length, ρ.s.length))

theorem holds_and_colors (I : Instance) (ρ : Env I.n) (a b : Builder) :
    Holds I ρ (and a b) ↔ Holds I ρ a ∧ Holds I ρ b := Iff.rfl

theorem holds_or_colors (I : Instance) (ρ : Env I.n) (a b : Builder) :
    Holds I ρ (or a b) ↔ Holds I ρ a ∨ Holds I ρ b := by
  classical
  change (¬ (¬ Holds I ρ a ∧ ¬ Holds I ρ b)) ↔ _
  tauto

private theorem holds_neg (I : Instance) (ρ : Env I.n) (a : Builder) :
    Holds I ρ (neg a) ↔ ¬ Holds I ρ a := Iff.rfl

theorem holds_imp_colors (I : Instance) (ρ : Env I.n) (a b : Builder) :
    Holds I ρ (imp a b) ↔ (Holds I ρ a → Holds I ρ b) := by
  classical
  change (¬ (Holds I ρ a ∧ ¬ Holds I ρ b)) ↔ _
  tauto

private theorem holds_exV (I : Instance) (ρ : Env I.n) (k : ℕ → Builder) :
    Holds I ρ (exV k) ↔
      ∃ a : Fin I.n, Holds I {ρ with v := ρ.v ++ [a]} (k ρ.v.length) := by
  simp only [Holds, exV, Sat, List.length_append, List.length_cons, List.length_nil]

theorem holds_allV_colors (I : Instance) (ρ : Env I.n) (k : ℕ → Builder) :
    Holds I ρ (allV k) ↔
      ∀ a : Fin I.n, Holds I {ρ with v := ρ.v ++ [a]} (k ρ.v.length) := by
  classical
  simp only [allV, holds_neg, holds_exV, not_exists, not_not]

private theorem holds_tt (I : Instance) (ρ : Env I.n) :
    Holds I ρ (atom Formula.tt) := by
  change ¬ False
  simp

theorem holds_bigOr_colors (I : Instance) (ρ : Env I.n) (bs : List Builder) :
    Holds I ρ (bigOr bs) ↔ ∃ b ∈ bs, Holds I ρ b := by
  induction bs with
  | nil => simp [Holds, bigOr, atom, Sat]
  | cons b bs ih =>
    simp only [bigOr, holds_or_colors, ih, List.mem_cons]
    constructor
    · rintro (hb | ⟨a,ha,hh⟩)
      · exact ⟨b, Or.inl rfl,hb⟩
      · exact ⟨a,Or.inr ha,hh⟩
    · rintro ⟨a,rfl | ha,hh⟩
      · exact Or.inl hh
      · exact Or.inr ⟨a,ha,hh⟩

private theorem holds_bigAnd (I : Instance) (ρ : Env I.n) (bs : List Builder) :
    Holds I ρ (bigAnd bs) ↔ ∀ b ∈ bs, Holds I ρ b := by
  induction bs with
  | nil => simp [bigAnd, holds_tt]
  | cons b bs ih =>
    simp only [bigAnd, holds_and_colors, ih, List.mem_cons]
    constructor
    · rintro ⟨hb,hs⟩ a (rfl | ha)
      · exact hb
      · exact hs a ha
    · intro h
      exact ⟨h b (Or.inl rfl), fun a ha => h a (Or.inr ha)⟩

theorem holds_or_ofFn_colors {M : ℕ} (I : Instance) (ρ : Env I.n) (f : Fin M → Builder) :
    Holds I ρ (bigOr (List.ofFn f)) ↔ ∃ i, Holds I ρ (f i) := by
  rw [holds_bigOr_colors]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨f i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

private theorem holds_and_ofFn {M : ℕ} (I : Instance) (ρ : Env I.n) (f : Fin M → Builder) :
    Holds I ρ (bigAnd (List.ofFn f)) ↔ ∀ i, Holds I ρ (f i) := by
  rw [holds_bigAnd]
  constructor
  · intro h i
    exact h (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact h i

theorem get_here_colors {α : Type} (v : List α) (a : α) : (v ++ [a])[v.length]? = some a := by
  simp

theorem holds_mem_at_colors (I : Instance) (ρ : Env I.n) (x X : ℕ)
    (a : Fin I.n) (S : Finset (Fin I.n)) (ha : ρ.v[x]? = some a) (hS : ρ.s[X]? = some S) :
    Holds I ρ (memV x X) ↔ a ∈ S := by
  simp [Holds, memV, atom, Sat, ha, hS]

/-- The exact `part` formula says that the named sets cover every vertex and
are pairwise disjoint; the two formulations are equivalent in any ambient
environment that gives the indicated set values. -/
theorem holds_part (I : Instance) (ρ : Env I.n) (M : ℕ)
    (C : ℕ → ℕ) (sets : Fin M → Finset (Fin I.n))
    (hsets : ∀ i : Fin M, ρ.s[C i]? = some (sets i)) :
    Holds I ρ (part M C) ↔
      ∀ a : Fin I.n,
        (∃ i, a ∈ sets i) ∧
        ∀ i j : Fin M, i < j → ¬ (a ∈ sets i ∧ a ∈ sets j) := by
  unfold part
  rw [holds_allV_colors]
  apply forall_congr'
  intro a
  simp only [holds_and_colors, holds_or_ofFn_colors, holds_and_ofFn]
  have hm (i : Fin M) :
      Holds I {ρ with v := ρ.v ++ [a]} (memV ρ.v.length (C i)) ↔ a ∈ sets i :=
    holds_mem_at_colors I _ _ _ a _ (get_here_colors _ _) (hsets i)
  simp only [hm]
  apply and_congr_right'
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : i < j
  · simp [h, holds_neg, holds_and_colors, hm]
  · simp [h, holds_tt]


theorem get_append_first_colors {α : Type} (v : List α) (a b : α) :
    ((v ++ [a]) ++ [b])[v.length]? = some a := by
  rw [List.getElem?_append_left (by simp), get_here_colors]

theorem holds_adj_at_colors (I : Instance) (ρ : Env I.n) (x y : ℕ)
    (a b : Fin I.n) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b) :
    Holds I ρ (adj x y) ↔ I.G.Adj a b := by
  simp [Holds, adj, atom, Sat, ha, hb]

private theorem holds_eq_at (I : Instance) (ρ : Env I.n) (x y : ℕ)
    (a b : Fin I.n) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b) :
    Holds I ρ (eqV x y) ↔ a = b := by
  simp [Holds, eqV, atom, Sat, ha, hb, eq_comm]

/-- Predecessor residue of a color (represented in the nonempty color type). -/
def predColor {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Successor residue of a color (represented in the nonempty color type). -/
def succColor {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The exact `adm` formula says that neighboring vertices carry the same
or consecutive labels modulo the number of colors. -/
theorem holds_adm (I : Instance) (ρ : Env I.n) (M : ℕ)
    (C : ℕ → ℕ) (sets : Fin M → Finset (Fin I.n))
    (hsets : ∀ i : Fin M, ρ.s[C i]? = some (sets i)) :
    Holds I ρ (adm M C) ↔
     ∀ (i : Fin M) (a b : Fin I.n), a ∈ sets i → I.G.Adj a b →
        b ∈ sets (predColor i) ∨ b ∈ sets i ∨ b ∈ sets (succColor i) := by
  unfold adm
  rw [holds_and_ofFn]
  apply forall_congr'
  intro i
  rw [holds_allV_colors]
  apply forall_congr'
  intro a
  rw [holds_allV_colors]
  apply forall_congr'
  intro b
  let ρ' := {ρ with v := (ρ.v ++ [a]) ++ [b]}
  change Holds I ρ'
    (imp (and (memV ρ.v.length (C i)) (adj ρ.v.length (ρ.v ++ [a]).length))
      (or (memV (ρ.v ++ [a]).length (C (predColor i)))
        (or (memV (ρ.v ++ [a]).length (C i)) (memV (ρ.v ++ [a]).length (C (succColor i)))))) ↔ _
  have ha : ρ'.v[ρ.v.length]? = some a := get_append_first_colors _ _ _
  have hb : ρ'.v[(ρ.v ++ [a]).length]? = some b := get_here_colors _ _
  simp only [holds_imp_colors, holds_and_colors, holds_or_colors, holds_mem_at_colors I ρ' _ _ _ _ ha (hsets i),
    holds_adj_at_colors I ρ' _ _ _ _ ha hb, holds_mem_at_colors I ρ' _ _ _ _ hb (hsets i),
    holds_mem_at_colors I ρ' _ _ _ _ hb (hsets (predColor i)),
    holds_mem_at_colors I ρ' _ _ _ _ hb (hsets (succColor i)), and_imp]


theorem get_append_old_colors {α : Type} (v w : List α) (i : ℕ) (a : α)
    (hi : v[i]? = some a) : (v ++ w)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).choose, hi]

/-- The exact `orient` formula gives every nonterminal vertex of the selected
path a neighbor on the path with successor color. -/
theorem holds_orient (I : Instance) (ρ : Env I.n) (M P t : ℕ)
    (C : ℕ → ℕ) (sets : Fin M → Finset (Fin I.n))
    (hsets : ∀ i : Fin M, ρ.s[C i]? = some (sets i))
    (A : Finset (Fin I.n)) (terminal : Fin I.n)
    (hA : ρ.s[P]? = some A) (ht : ρ.v[t]? = some terminal) :
    Holds I ρ (orient M P t C) ↔
      ∀ a : Fin I.n, (a ∈ A ∧ a ≠ terminal) →
        ∃ b : Fin I.n, b ∈ A ∧ I.G.Adj a b ∧
          ∃ i : Fin M, a ∈ sets i ∧ b ∈ sets (succColor i) := by
  unfold orient
  rw [holds_allV_colors]
  apply forall_congr'
  intro a
  let ρ' := {ρ with v := ρ.v ++ [a]}
  have ha : ρ'.v[ρ.v.length]? = some a := get_here_colors _ _
  have ht' : ρ'.v[t]? = some terminal := get_append_old_colors _ _ _ _ ht
  change Holds I ρ' (imp (and (memV ρ.v.length P) (neg (eqV ρ.v.length t)))
    (exV fun y => and (memV y P) (and (adj ρ.v.length y)
      (bigOr (List.ofFn fun i : Fin M =>
        and (memV ρ.v.length (C i)) (memV y (C (succColor i)))))))) ↔ _
  simp only [holds_imp_colors, holds_and_colors, holds_neg, holds_mem_at_colors I ρ' _ _ _ _ ha hA,
    holds_eq_at I ρ' _ _ _ _ ha ht']
  apply imp_congr_right
  intro _
  rw [holds_exV]
  apply exists_congr
  intro b
  let ρ'' := {ρ with v := (ρ.v ++ [a]) ++ [b]}
  have ha' : ρ''.v[ρ.v.length]? = some a := get_append_first_colors _ _ _
  have hb' : ρ''.v[ρ'.v.length]? = some b := get_here_colors _ _
  change Holds I ρ'' (and (memV ρ'.v.length P) (and (adj ρ.v.length ρ'.v.length)
      (bigOr (List.ofFn fun i : Fin M =>
        and (memV ρ.v.length (C i)) (memV ρ'.v.length (C (succColor i))))))) ↔ _
  simp only [holds_and_colors, holds_or_ofFn_colors, holds_mem_at_colors I ρ'' _ _ _ _ hb' hA,
    holds_adj_at_colors I ρ'' _ _ _ _ ha' hb']
  apply and_congr_right'
  apply and_congr_right'
  apply exists_congr
  intro i
  exact and_congr (holds_mem_at_colors I ρ'' _ _ _ _ ha' (hsets i))
    (holds_mem_at_colors I ρ'' _ _ _ _ hb' (hsets (succColor i)))


private theorem holds_exVS (I : Instance) (ρ : Env I.n) (k : ℕ → Builder) :
    Holds I ρ (exVS k) ↔
      ∃ a : Finset (Fin I.n), Holds I {ρ with s := ρ.s ++ [a]} (k ρ.s.length) := by
  simp only [Holds, exVS, Sat, List.length_append, List.length_cons, List.length_nil]

/-- All the sets bound by the builder are appended in order; the index
function selects their exact locations and matches the zero fallback. -/
theorem holds_exVSn (I : Instance) (ρ : Env I.n) (m : ℕ)
    (k : (ℕ → ℕ) → Builder) :
    Holds I ρ (exVSn m k) ↔
      ∃ L : List (Finset (Fin I.n)), L.length = m ∧
        Holds I {ρ with s := ρ.s ++ L}
          (k (fun i => if i < m then ρ.s.length + i else 0)) := by
  induction m generalizing ρ k with
  | zero =>
    constructor
    · intro h
      exact ⟨[],rfl,by simpa [exVSn] using h⟩
    · rintro ⟨L,hL,h⟩
      have hL' : L = [] := by simpa using hL
      subst L
      simpa [exVSn] using h
  | succ m ih =>
    simp only [exVSn, holds_exVS]
    conv in Holds I _ (exVSn m _) =>
      rw [ih]
    have hidx (i : ℕ) :
        (if i = 0 then ρ.s.length else
          (if i - 1 < m then ρ.s.length + 1 + (i - 1) else 0)) =
        (if i < m + 1 then ρ.s.length + i else 0) := by
      by_cases hz : i = 0
      · simp [hz]
      · have hcond : (i - 1 < m) ↔ i < m + 1 := by omega
        simp only [if_neg hz,hcond]
        split <;> omega
    have h (a : Finset (Fin I.n)) (L : List (Finset (Fin I.n))) :
        Holds I {ρ with s := (ρ.s ++ [a]) ++ L}
          (k (fun i => if i = 0 then ρ.s.length else
            (if i - 1 < m then (ρ.s ++ [a]).length + (i - 1) else 0))) ↔
        Holds I {ρ with s := ρ.s ++ (a :: L)}
          (k (fun i => if i < m + 1 then ρ.s.length + i else 0)) := by
      simp only [List.length_append, List.length_singleton, hidx, List.append_assoc, List.singleton_append]
    constructor
    · rintro ⟨a,L,hL,hbody⟩
      exact ⟨a::L,by simp [hL],(h a L).mp hbody⟩
    · rintro ⟨L,hL,hbody⟩
      cases L with
      | nil => simp at hL
      | cons a L =>
        exact ⟨a,L,by simpa using hL,(h a L).mpr hbody⟩


/-- The pure graph-theoretic content of the finite coloring witness. -/
def ColorWitness (I : Instance) {M : ℕ} (A : Finset (Fin I.n))
    (terminal : Fin I.n) (sets : Fin M → Finset (Fin I.n)) : Prop :=
  (∀ a : Fin I.n, (∃ i, a ∈ sets i) ∧
     ∀ i j : Fin M, i < j → ¬ (a ∈ sets i ∧ a ∈ sets j)) ∧
  (∀ (i : Fin M) (a b : Fin I.n), a ∈ sets i → I.G.Adj a b →
     b ∈ sets (predColor i) ∨ b ∈ sets i ∨ b ∈ sets (succColor i)) ∧
  (∀ a : Fin I.n, (a ∈ A ∧ a ≠ terminal) →
     ∃ b : Fin I.n, b ∈ A ∧ I.G.Adj a b ∧
       ∃ i : Fin M, a ∈ sets i ∧ b ∈ sets (succColor i))

/-- Separate the exact certificate into the path formula and the fully
decoded existential finite coloring certificate. -/
theorem holds_certSP_colors (I : Instance) (ρ : Env I.n) (M P s t : ℕ)
    (A : Finset (Fin I.n)) (terminal : Fin I.n)
    (hA : ρ.s[P]? = some A) (ht : ρ.v[t]? = some terminal) :
    Holds I ρ (certSP M P s t) ↔
      Holds I ρ (path P s t) ∧ ∃ sets : Fin M → Finset (Fin I.n),
        ColorWitness I A terminal sets := by
  unfold certSP
  rw [holds_and_colors, holds_exVSn]
  apply and_congr_right'
  let C : ℕ → ℕ := fun i => if i < M then ρ.s.length + i else 0
  have heval (L : List (Finset (Fin I.n))) (sets : Fin M → Finset (Fin I.n))
      (hget : ∀ i : Fin M, L[i.val]? = some (sets i)) :
      Holds I {ρ with s := ρ.s ++ L}
        (and (part M C) (and (adm M C) (orient M P t C))) ↔
      ColorWitness I A terminal sets := by
    let ρ' := {ρ with s := ρ.s ++ L}
    have hC (i : Fin M) : ρ'.s[C i]? = some (sets i) := by
      change (ρ.s ++ L)[C i.val]? = some (sets i)
      rw [show C i.val = ρ.s.length + i.val by simp [C, i.isLt],
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hget i
    have hA' : ρ'.s[P]? = some A := get_append_old_colors _ _ _ _ hA
    change Holds I ρ' _ ↔ _
    simp only [ColorWitness, holds_and_colors, holds_part I ρ' M C sets hC,
      holds_adm I ρ' M C sets hC, holds_orient I ρ' M P t C sets hC A terminal hA' ht]
  constructor
  · rintro ⟨L,hL,hh⟩
    let sets (i : Fin M) := L[i.val]'(by rw [hL]; exact i.isLt)
    have hget (i : Fin M) : L[i.val]? = some (sets i) :=
      List.getElem?_eq_some_iff.mpr ⟨by rw [hL]; exact i.isLt,rfl⟩
    exact ⟨sets,(heval L sets hget).mp hh⟩
  · rintro ⟨sets,hh⟩
    let L := List.ofFn sets
    have hget (i : Fin M) : L[i.val]? = some (sets i) := by simp [L, i.isLt]
    exact ⟨L,by simp [L],(heval L sets hget).mpr hh⟩


/-- Replace set-valued color classes by a single label at each vertex. No
nonemptiness assumption on the vertex universe is needed. -/
theorem exists_colorWitness_iff_labels (I : Instance) (M : ℕ)
    (A : Finset (Fin I.n)) (terminal : Fin I.n) :
    (∃ sets : Fin M → Finset (Fin I.n), ColorWitness I A terminal sets) ↔
    ∃ lab : Fin I.n → Fin M,
      (∀ a b, I.G.Adj a b →
        lab b = predColor (lab a) ∨ lab b = lab a ∨ lab b = succColor (lab a)) ∧
      (∀ a : Fin I.n, (a ∈ A ∧ a ≠ terminal) →
        ∃ b : Fin I.n, b ∈ A ∧ I.G.Adj a b ∧ lab b = succColor (lab a)) := by
  classical
  constructor
  · rintro ⟨sets,hcover,hadm,horient⟩
    let lab (a : Fin I.n) : Fin M := (hcover a).1.choose
    have hmem (a : Fin I.n) : a ∈ sets (lab a) := (hcover a).1.choose_spec
    have huniq (a : Fin I.n) (i j : Fin M) (hi : a ∈ sets i) (hj : a ∈ sets j) : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact ((hcover a).2 i j h ⟨hi,hj⟩).elim
      · exact h
      · exact ((hcover a).2 j i h ⟨hj,hi⟩).elim
    refine ⟨lab,?_,?_⟩
    · intro a b hab
      rcases hadm (lab a) a b (hmem a) hab with h | h | h
      · exact Or.inl (huniq b _ _ (hmem b) h)
      · exact Or.inr (Or.inl (huniq b _ _ (hmem b) h))
      · exact Or.inr (Or.inr (huniq b _ _ (hmem b) h))
    · intro a ha
      obtain ⟨b,hb,hab,i,hi,hsi⟩ := horient a ha
      rw [← huniq a _ _ (hmem a) hi] at hsi
      exact ⟨b,hb,hab,huniq b _ _ (hmem b) hsi⟩
  · rintro ⟨lab,hadm,horient⟩
    let sets (i : Fin M) : Finset (Fin I.n) := Finset.univ.filter (fun a => lab a = i)
    have hmem (a : Fin I.n) (i : Fin M) : a ∈ sets i ↔ lab a = i := by simp [sets]
    refine ⟨sets,?_,?_,?_⟩
    · intro a
      refine ⟨⟨lab a,(hmem a _).mpr rfl⟩,?_⟩
      intro i j hij ⟨hi,hj⟩
      exact (ne_of_lt hij) (((hmem a i).mp hi).symm.trans ((hmem a j).mp hj))
    · intro i a b ha hab
      have e : lab a = i := (hmem a i).mp ha
      rcases hadm a b hab with h | h | h
      · exact Or.inl ((hmem b _).mpr (by simpa only [e] using h))
      · exact Or.inr (Or.inl ((hmem b _).mpr (h.trans e)))
      · exact Or.inr (Or.inr ((hmem b _).mpr (by simpa only [e] using h)))
    · intro a ha
      obtain ⟨b,hb,hab,hnext⟩ := horient a ha
      exact ⟨b,hb,hab,lab a,(hmem a _).mpr rfl,(hmem b _).mpr hnext⟩


private theorem cast_predColor {M : ℕ} (i : Fin M) :
    ((predColor i).val : ZMod M) = (i.val : ZMod M) - 1 := by
  change (((i.val + M - 1) % M : ℕ) : ZMod M) = (i.val : ZMod M) - 1
  rw [ZMod.natCast_mod, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add,
    ZMod.natCast_self, add_zero, Nat.cast_one]

private theorem cast_succColor {M : ℕ} (i : Fin M) :
    ((succColor i).val : ZMod M) = (i.val : ZMod M) + 1 := by
  change (((i.val + 1) % M : ℕ) : ZMod M) = (i.val : ZMod M) + 1
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- Exact correspondence from the MSO witness to the modular-potential
premises in the graph proof. Positivity allows taking residue representatives. -/
theorem exists_colorWitness_iff_zmod (I : Instance) (M : ℕ) (hM : 0 < M)
    (A : Finset (Fin I.n)) (terminal : Fin I.n) :
    (∃ sets : Fin M → Finset (Fin I.n), ColorWitness I A terminal sets) ↔
    ∃ c : Fin I.n → ZMod M,
      (∀ a b, I.G.Adj a b → ∃ j : ℤ, |j| ≤ 1 ∧ c b - c a = (j : ZMod M)) ∧
      (∀ a : Fin I.n, (a ∈ A ∧ a ≠ terminal) →
        ∃ b : Fin I.n, b ∈ A ∧ I.G.Adj a b ∧ c b - c a = 1) := by
  rw [exists_colorWitness_iff_labels]
  constructor
  · rintro ⟨lab,hadm,horient⟩
    refine ⟨fun a => ((lab a).val : ZMod M),?_,?_⟩
    · intro a b hab
      rcases hadm a b hab with h | h | h
      · refine ⟨-1,by decide,?_⟩
        dsimp only
        rw [h, cast_predColor, sub_right_comm, sub_self, zero_sub]
        simp
      · exact ⟨0,by decide,by simp [h]⟩
      · exact ⟨1,by decide,by dsimp only; rw [h,cast_succColor]; simp⟩
    · intro a ha
      obtain ⟨b,hb,hab,h⟩ := horient a ha
      exact ⟨b,hb,hab,by dsimp only; rw [h,cast_succColor]; simp⟩
  · rintro ⟨c,hadm,horient⟩
    let : NeZero M := ⟨Nat.ne_of_gt hM⟩
    let lab (a : Fin I.n) : Fin M := ⟨(c a).val, (c a).val_lt⟩
    have hc (a : Fin I.n) : ((lab a).val : ZMod M) = c a := ZMod.natCast_zmod_val _
    have hinj : Function.Injective (fun i : Fin M => (i.val : ZMod M)) := by
      intro i j h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
        using (congrArg ZMod.val h)
    refine ⟨lab,?_,?_⟩
    · intro a b hab
      obtain ⟨j,hj,h⟩ := hadm a b hab
      have bounds := abs_le.mp hj
      have casesj : j = -1 ∨ j = 0 ∨ j = 1 := by omega
      have he := sub_eq_iff_eq_add.mp h
      rcases casesj with rfl | rfl | rfl
      · apply Or.inl
        apply hinj
        simpa only [hc,cast_predColor,Int.cast_neg,Int.cast_one,add_comm,sub_eq_add_neg] using he
      · apply Or.inr ∘ Or.inl
        apply hinj
        simpa only [hc,Int.cast_zero,zero_add] using he
      · apply Or.inr ∘ Or.inr
        apply hinj
        simpa only [hc,cast_succColor,Int.cast_one,add_comm] using he
    · intro a ha
      obtain ⟨b,hb,hab,h⟩ := horient a ha
      refine ⟨b,hb,hab,hinj ?_⟩
      simpa only [hc,cast_succColor,add_comm] using (sub_eq_iff_eq_add.mp h)

end MetricMSO.Builder


end

section

set_option autoImplicit false

namespace MetricMSO.SPSemantics

open Builder

-- These normalizations are useful with arbitrary (not only initial) contexts.
theorem sat_memV {I : Instance} (ρ : Env I.n) (x X : ℕ)
    (a : Fin I.n) (S : Finset (Fin I.n))
    (ha : ρ.v[x]? = some a) (hS : ρ.s[X]? = some S) (d : ℕ × ℕ) :
    Sat I ρ (Builder.memV x X d) ↔ a ∈ S := by
  simp [Builder.memV, Builder.atom, Sat, ha, hS]

theorem sat_adj {I : Instance} (ρ : Env I.n) (x y : ℕ)
    (a b : Fin I.n) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b)
    (d : ℕ × ℕ) :
    Sat I ρ (Builder.adj x y d) ↔ I.G.Adj a b := by
  simp [Builder.adj, Builder.atom, Sat, ha, hb]

theorem sat_eqV {I : Instance} (ρ : Env I.n) (x y : ℕ)
    (a b : Fin I.n) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b)
    (d : ℕ × ℕ) :
    Sat I ρ (Builder.eqV x y d) ↔ a = b := by
  simp [Builder.eqV, Builder.atom, Sat, ha, hb, eq_comm]

/-- The exact subset builder is equivalent to set inclusion given correctly
scoped set levels. -/
theorem sat_subset {I : Instance} (ρ : Env I.n) (Y P : ℕ)
    (S T : Finset (Fin I.n)) (hS : ρ.s[Y]? = some S) (hT : ρ.s[P]? = some T) :
    Sat I ρ (Builder.subset Y P (ρ.v.length, ρ.s.length)) ↔ S ⊆ T := by
  classical
  simp [Builder.subset, Builder.allV, Builder.exV, Builder.neg,
    Builder.imp, Formula.imp, Sat, Builder.memV, Builder.atom,
    hS, hT]
  rfl

theorem sat_deg1 {I : Instance} (ρ : Env I.n) (x P : ℕ)
    (a : Fin I.n) (S : Finset (Fin I.n))
    (ha : ρ.v[x]? = some a) (hS : ρ.s[P]? = some S) :
    Sat I ρ (Builder.deg1 x P (ρ.v.length, ρ.s.length)) ↔
      ∃ y ∈ S, I.G.Adj a y ∧ ∀ z ∈ S, I.G.Adj a z → z = y := by
  classical
  have hxl := (List.getElem?_eq_some_iff.mp ha).choose
  simp [Builder.deg1, Builder.exV, Builder.and, Builder.memV, Builder.atom, Builder.adj,
    Builder.eqV, Builder.allV, Builder.neg, Builder.imp, Formula.imp, Sat, hS, ha,
    List.getElem?_append_left hxl,
    eq_comm]

theorem sat_deg2 {I : Instance} (ρ : Env I.n) (x P : ℕ)
    (a : Fin I.n) (S : Finset (Fin I.n))
    (ha : ρ.v[x]? = some a) (hS : ρ.s[P]? = some S) :
    Sat I ρ (Builder.deg2 x P (ρ.v.length, ρ.s.length)) ↔
      ∃ y z, y ≠ z ∧ y ∈ S ∧ z ∈ S ∧ I.G.Adj a y ∧ I.G.Adj a z ∧
      ∀ w ∈ S, I.G.Adj a w → w = y ∨ w = z := by
  classical
  have hxl := (List.getElem?_eq_some_iff.mp ha).choose
  simp [Builder.deg2, Builder.exV, Builder.and, Builder.memV, Builder.atom, Builder.adj,
    Builder.eqV, Builder.allV, Builder.neg, Builder.imp, Builder.or, Formula.imp, Formula.or,
    Sat, hS, ha, List.getElem?_append_left hxl, eq_comm, Nat.add_assoc]
  grind

theorem sat_conn {I : Instance} (ρ : Env I.n) (P : ℕ)
    (S : Finset (Fin I.n)) (hS : ρ.s[P]? = some S) :
    Sat I ρ (Builder.conn P (ρ.v.length, ρ.s.length)) ↔
      ∀ Y : Finset (Fin I.n), Y ⊆ S → Y.Nonempty → (∃ x ∈ S, x ∉ Y) →
        ∃ u ∈ Y, ∃ v ∈ S, v ∉ Y ∧ I.G.Adj u v := by
  classical
  obtain ⟨hPl, hval⟩ := List.getElem?_eq_some_iff.mp hS
  simp [Builder.conn, Builder.subset, Builder.exV, Builder.exVS, Builder.and,
    Builder.memV, Builder.atom, Builder.adj, Builder.allV, Builder.allVS, Builder.neg,
    Builder.imp, Formula.imp, Sat, hPl, hval, List.getElem?_append_left,
    Finset.Nonempty, and_imp, exists_and_left, and_assoc, and_left_comm]
  constructor <;> intro h <;> grind [HasSubset.Subset]

private theorem sat_or {I : Instance} (ρ : Env I.n) (a b : Builder) (d : ℕ × ℕ) :
    Sat I ρ (Builder.or a b d) ↔ Sat I ρ (a d) ∨ Sat I ρ (b d) := by
  classical
  simp [Builder.or, Formula.or, Sat]; tauto

private theorem sat_imp {I : Instance} (ρ : Env I.n) (a b : Builder) (d : ℕ × ℕ) :
    Sat I ρ (Builder.imp a b d) ↔ (Sat I ρ (a d) → Sat I ρ (b d)) := by
  classical
  simp [Builder.imp, Formula.imp, Sat]

private theorem sat_allV {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) (d : ℕ × ℕ) :
    Sat I ρ (Builder.allV k d) ↔
      ∀ x : Fin I.n, Sat I {ρ with v := ρ.v ++ [x]} (k d.1 (d.1+1,d.2)) := by
  classical
  simp [Builder.allV, Builder.neg, Builder.exV, Sat]

set_option maxHeartbeats 800000 in
/-- The canonical path atom's exact semantic constraints before graph reconstruction. -/
theorem sat_path_canonical (I : Instance) (A : Finset (Fin I.n)) (s t : Fin I.n) :
    Sat I ⟨[s,t], [], [A], []⟩ (Builder.path 0 0 1 (2,1)) ↔
      (s = t ∧ A = {s}) ∨
      (s ≠ t ∧ s ∈ A ∧ t ∈ A ∧
        (∀ Y : Finset (Fin I.n), Y ⊆ A → Y.Nonempty → (∃ x ∈ A, x ∉ Y) →
          ∃ u ∈ Y, ∃ v ∈ A, v ∉ Y ∧ I.G.Adj u v) ∧
        (∀ x ∈ A,
          ((x = s ∨ x = t) → ∃ y ∈ A, I.G.Adj x y ∧ ∀ z ∈ A, I.G.Adj x z → z = y) ∧
          (x ≠ s ∧ x ≠ t → ∃ y z, y ≠ z ∧ y ∈ A ∧ z ∈ A ∧ I.G.Adj x y ∧ I.G.Adj x z ∧
            ∀ w ∈ A, I.G.Adj x w → w = y ∨ w = z))) := by
  classical
  let ρ : Env I.n := ⟨[s,t], [], [A], []⟩
  change Sat I ρ (Builder.path 0 0 1 (2,1)) ↔ _
  have connH := sat_conn (I := I) ρ 0 A rfl
  have de1 (v : Fin I.n) :
      Sat I ⟨[s,t,v], [], [A], []⟩ (Builder.deg1 2 0 (3,1)) ↔
        ∃ y ∈ A, I.G.Adj v y ∧ ∀ z ∈ A, I.G.Adj v z → z = y :=
    sat_deg1 (I := I) { ρ with v := ρ.v ++ [v] } 2 0 v A rfl rfl
  have de2 (v : Fin I.n) :
      Sat I ⟨[s,t,v], [], [A], []⟩ (Builder.deg2 2 0 (3,1)) ↔
        ∃ y z, y ≠ z ∧ y ∈ A ∧ z ∈ A ∧ I.G.Adj v y ∧ I.G.Adj v z ∧
          ∀ w ∈ A, I.G.Adj v w → w = y ∨ w = z :=
    sat_deg2 (I := I) { ρ with v := ρ.v ++ [v] } 2 0 v A rfl rfl
  have hconn : Sat I ⟨[s,t], [], [A], []⟩ (Builder.conn 0 (2,1)) ↔ _ := connH
  simp only [Builder.path, sat_or, sat_imp, sat_allV, Builder.and, Builder.neg, Sat]
  simp [hconn, de1, de2, ρ, Builder.eqV, Builder.memV, Builder.atom, Sat, eq_comm]
  have sing : (∀ x : Fin I.n, (x ∈ A → s = x) ∧ (s = x → x ∈ A)) ↔ A = {s} := by
    rw [Finset.ext_iff]
    simp only [Finset.mem_singleton, eq_comm]
    exact forall_congr' fun _ => Iff.intro (fun ⟨h,k⟩ => ⟨h,k⟩) (fun h => ⟨h.mp,h.mpr⟩)
  rw [sing]

end MetricMSO.SPSemantics

end

section
namespace MetricMSO
namespace SPSyntax

private def Good (b : Builder) : Prop := ∀ d, IsMSO1 (b d)

private theorem false_good : Good (Builder.atom .ff) := by
  intro d; exact ⟨rfl, rfl, rfl⟩

private theorem true_good : Good (Builder.atom Formula.tt) := by
  intro d; exact ⟨rfl, rfl, rfl⟩

private theorem mem_good (x X : ℕ) : Good (Builder.memV x X) := by
  intro d; exact ⟨rfl, rfl, rfl⟩

private theorem adj_good (x y : ℕ) : Good (Builder.adj x y) := by
  intro d; exact ⟨rfl, rfl, rfl⟩

private theorem eq_good (x y : ℕ) : Good (Builder.eqV x y) := by
  intro d; exact ⟨rfl, rfl, rfl⟩

private theorem neg_good {a : Builder} (ha : Good a) : Good (Builder.neg a) := by
  intro d; exact ha d

private theorem and_good {a b : Builder} (ha : Good a) (hb : Good b) :
    Good (Builder.and a b) := by
  intro d
  have h₁ := ha d
  have h₂ := hb d
  simp [IsMSO1, Builder.and, Formula.isCMSO1, Formula.noMetric, Formula.noCard] at *
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2.1, h₂.2.1⟩, h₁.2.2, h₂.2.2⟩

private theorem or_good {a b : Builder} (ha : Good a) (hb : Good b) :
    Good (Builder.or a b) :=
  neg_good (and_good (neg_good ha) (neg_good hb))

private theorem imp_good {a b : Builder} (ha : Good a) (hb : Good b) :
    Good (Builder.imp a b) :=
  neg_good (and_good ha (neg_good hb))

private theorem exV_good {k : ℕ → Builder} (hk : ∀ n, Good (k n)) :
    Good (Builder.exV k) := by intro d; exact hk d.1 (d.1 + 1, d.2)

private theorem exVS_good {k : ℕ → Builder} (hk : ∀ n, Good (k n)) :
    Good (Builder.exVS k) := by intro d; exact hk d.2 (d.1, d.2 + 1)

private theorem allV_good {k : ℕ → Builder} (hk : ∀ n, Good (k n)) :
    Good (Builder.allV k) :=
  neg_good (exV_good fun n => neg_good (hk n))

private theorem allVS_good {k : ℕ → Builder} (hk : ∀ n, Good (k n)) :
    Good (Builder.allVS k) :=
  neg_good (exVS_good fun n => neg_good (hk n))

private theorem bigOr_good (bs : List Builder) (h : ∀ b ∈ bs, Good b) :
    Good (Builder.bigOr bs) := by
  induction bs with
  | nil => exact false_good
  | cons a bs ih =>
    exact or_good (h a (List.mem_cons_self)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem bigAnd_good (bs : List Builder) (h : ∀ b ∈ bs, Good b) :
    Good (Builder.bigAnd bs) := by
  induction bs with
  | nil => exact true_good
  | cons a bs ih =>
    exact and_good (h a (List.mem_cons_self)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem exVSn_good (m : ℕ) (k : (ℕ → ℕ) → Builder) (h : ∀ C, Good (k C)) :
    Good (Builder.exVSn m k) := by
  induction m generalizing k with
  | zero => exact h _
  | succ m ih => exact exVS_good (fun _ => ih _ fun _ => h _)

private theorem path_good (P s t : ℕ) : Good (Builder.path P s t) := by
  unfold Builder.path Builder.conn Builder.subset Builder.deg1 Builder.deg2
  repeat' first
  | apply or_good
  | apply and_good
  | apply imp_good
  | apply neg_good
  | apply allVS_good
  | apply allV_good
  | apply exV_good
  | exact mem_good _ _
  | exact adj_good _ _
  | exact eq_good _ _
  | intro x
  all_goals exact ⟨rfl, rfl, rfl⟩

private theorem part_good (M : ℕ) (C : ℕ → ℕ) : Good (Builder.part M C) := by
  unfold Builder.part
  apply allV_good
  intro x
  apply and_good
  · apply bigOr_good
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact mem_good _ _
  · apply bigAnd_good
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    apply bigAnd_good
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    split
    · exact neg_good (and_good (mem_good _ _) (mem_good _ _))
    · exact true_good

private theorem adm_good (M : ℕ) (C : ℕ → ℕ) : Good (Builder.adm M C) := by
  unfold Builder.adm
  apply bigAnd_good
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact allV_good fun _ => allV_good fun _ =>
    imp_good (and_good (mem_good _ _) (adj_good _ _))
      (or_good (mem_good _ _) (or_good (mem_good _ _) (mem_good _ _)))

private theorem orient_good (M P t : ℕ) (C : ℕ → ℕ) : Good (Builder.orient M P t C) := by
  unfold Builder.orient
  apply allV_good
  intro x
  apply imp_good (and_good (mem_good _ _) (neg_good (eq_good _ _)))
  apply exV_good
  intro y
  apply and_good (mem_good _ _)
  apply and_good (adj_good _ _)
  apply bigOr_good
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact and_good (mem_good _ _) (mem_good _ _)

/-- Pure syntax of the exact platform shortest-path MSO certificate, in any context. -/
theorem certSP_isMSO1 (M P s t dV dS : ℕ) :
    IsMSO1 (certSP M P s t dV dS) := by
  apply and_good (path_good _ _ _) _ (dV, dS)
  apply exVSn_good
  intro C
  exact and_good (part_good _ _) (and_good (adm_good _ _) (orient_good _ _ _ _))

end SPSyntax
end MetricMSO

end

section

namespace MetricMSO
namespace Builder

open ExponomialAssortment.FPTAS (encodeNat)

/-- A variable whose serialized level fits one unit with parameter D. -/
def LevelOK (D x : ℕ) : Prop := (encodeNat x).length ≤ 2 * D + 1

/-- A builder with at most k size units, reserving r extra variable levels. -/
def SizeOK (D r k : ℕ) (b : Builder) : Prop :=
  ∀ d, d.1 + d.2 + r ≤ D → (b d).length ≤ k * (4 * D + 25)

private theorem Bpos (D : ℕ) : 0 < 4 * D + 25 := by omega

private theorem levelOfLe {D x : ℕ} (h : x ≤ D) : LevelOK D x := by
  have hsize : x.size ≤ D := Nat.size_le.mpr (lt_of_le_of_lt h Nat.lt_two_pow_self)
  simp [LevelOK, encodeNat, Nat.size_eq_bits_len]
  omega

private theorem weaken {D r r' k k' : ℕ} {b : Builder}
    (hr : r ≤ r') (hk : k ≤ k') (hb : SizeOK D r k b) : SizeOK D r' k' b :=
  fun d hd => (hb d (by omega)).trans (Nat.mul_le_mul_right _ hk)

private theorem len_ff (D r : ℕ) : SizeOK D r 1 (atom .ff) := by
  intro d _
  simp [atom, Formula.length, Formula.encode, Formula.tag]
  try omega

private theorem len_tt (D r : ℕ) : SizeOK D r 1 (atom Formula.tt) := by
  intro d _
  simp [atom, Formula.length, Formula.tt, Formula.encode, Formula.tag]
  try omega

private theorem len_mem {D r x X : ℕ} (hx : LevelOK D x) (hX : LevelOK D X) :
    SizeOK D r 1 (memV x X) := by
  intro d _
  simp [memV, atom, Formula.length, Formula.encode, Formula.tag]
  unfold LevelOK at hx hX
  omega

private theorem len_adj {D r x y : ℕ} (hx : LevelOK D x) (hy : LevelOK D y) :
    SizeOK D r 1 (adj x y) := by
  intro d _
  simp [adj, atom, Formula.length, Formula.encode, Formula.tag]
  unfold LevelOK at hx hy
  omega

private theorem len_eq {D r x y : ℕ} (hx : LevelOK D x) (hy : LevelOK D y) :
    SizeOK D r 1 (eqV x y) := by
  intro d _
  simp [eqV, atom, Formula.length, Formula.encode, Formula.tag]
  unfold LevelOK at hx hy
  omega

private theorem len_neg {D r a : ℕ} {b : Builder} (hb : SizeOK D r a b) :
    SizeOK D r (a + 1) (neg b) := by
  intro d h
  have h₁ := hb d h
  simp [neg, Formula.length, Formula.encode, Formula.tag] at h₁ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_and {D r a b : ℕ} {f g : Builder}
    (hf : SizeOK D r a f) (hg : SizeOK D r b g) : SizeOK D r (a + b + 1) (and f g) := by
  intro d h
  have h₁ := hf d h
  have h₂ := hg d h
  simp [and, Formula.length, Formula.encode, Formula.tag] at h₁ h₂ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_or {D r a b : ℕ} {f g : Builder}
    (hf : SizeOK D r a f) (hg : SizeOK D r b g) : SizeOK D r (a + b + 1) (or f g) := by
  intro d h
  have h₁ := hf d h
  have h₂ := hg d h
  simp [or, Formula.or, Formula.length, Formula.encode, Formula.tag] at h₁ h₂ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_imp {D r a b : ℕ} {f g : Builder}
    (hf : SizeOK D r a f) (hg : SizeOK D r b g) : SizeOK D r (a + b + 1) (imp f g) := by
  intro d h
  have h₁ := hf d h
  have h₂ := hg d h
  simp [imp, Formula.imp, Formula.length, Formula.encode, Formula.tag] at h₁ h₂ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_exV {D r a : ℕ} {k : ℕ → Builder}
    (hk : ∀ x, LevelOK D x → SizeOK D r a (k x)) : SizeOK D (r + 1) (a + 1) (exV k) := by
  rintro ⟨v,s⟩ h
  have h₁ := hk v (levelOfLe (by simp at h; omega)) (v + 1,s) (by simp at h ⊢; omega)
  simp [exV, Formula.length, Formula.encode, Formula.tag] at h₁ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_allV {D r a : ℕ} {k : ℕ → Builder}
    (hk : ∀ x, LevelOK D x → SizeOK D r a (k x)) : SizeOK D (r + 1) (a + 1) (allV k) := by
  rintro ⟨v,s⟩ h
  have h₁ := hk v (levelOfLe (by simp at h; omega)) (v + 1,s) (by simp at h ⊢; omega)
  simp [allV, neg, exV, Formula.length, Formula.encode, Formula.tag] at h₁ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_exVS {D r a : ℕ} {k : ℕ → Builder}
    (hk : ∀ x, LevelOK D x → SizeOK D r a (k x)) : SizeOK D (r + 1) (a + 1) (exVS k) := by
  rintro ⟨v,s⟩ h
  have h₁ := hk s (levelOfLe (by simp at h; omega)) (v,s + 1) (by simp at h ⊢; omega)
  simp [exVS, Formula.length, Formula.encode, Formula.tag] at h₁ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem len_allVS {D r a : ℕ} {k : ℕ → Builder}
    (hk : ∀ x, LevelOK D x → SizeOK D r a (k x)) : SizeOK D (r + 1) (a + 1) (allVS k) := by
  rintro ⟨v,s⟩ h
  have h₁ := hk s (levelOfLe (by simp at h; omega)) (v,s + 1) (by simp at h ⊢; omega)
  simp [allVS, neg, exVS, Formula.length, Formula.encode, Formula.tag] at h₁ ⊢
  simp only [Nat.add_mul, Nat.one_mul]
  omega


private theorem len_and_max {D r s a b : ℕ} {f g : Builder}
    (hf : SizeOK D r a f) (hg : SizeOK D s b g) : SizeOK D (max r s) (a + b + 1) (and f g) :=
  len_and (weaken (Nat.le_max_left ..) (le_refl _) hf) (weaken (Nat.le_max_right ..) (le_refl _) hg)

private theorem len_or_max {D r s a b : ℕ} {f g : Builder}
    (hf : SizeOK D r a f) (hg : SizeOK D s b g) : SizeOK D (max r s) (a + b + 1) (or f g) :=
  len_or (weaken (Nat.le_max_left ..) (le_refl _) hf) (weaken (Nat.le_max_right ..) (le_refl _) hg)

private theorem len_imp_max {D r s a b : ℕ} {f g : Builder}
    (hf : SizeOK D r a f) (hg : SizeOK D s b g) : SizeOK D (max r s) (a + b + 1) (imp f g) :=
  len_imp (weaken (Nat.le_max_left ..) (le_refl _) hf) (weaken (Nat.le_max_right ..) (le_refl _) hg)

private theorem len_bigOr {D r a : ℕ} {l : List Builder}
    (hl : ∀ b ∈ l, SizeOK D r a b) : SizeOK D r (l.length * (a + 1) + 1) (bigOr l) := by
  induction l with
  | nil => simpa [bigOr, Nat.zero_mul] using len_ff D r
  | cons b l ih =>
    have h := len_or (hl b (List.mem_cons_self)) (ih fun b' hb' => hl b' (List.mem_cons_of_mem b hb'))
    apply weaken (le_refl _) _ h
    simp [Nat.add_mul]
    omega

private theorem len_bigAnd {D r a : ℕ} {l : List Builder}
    (hl : ∀ b ∈ l, SizeOK D r a b) : SizeOK D r (l.length * (a + 1) + 1) (bigAnd l) := by
  induction l with
  | nil => simpa [bigAnd, Nat.zero_mul] using len_tt D r
  | cons b l ih =>
    have h := len_and (hl b (List.mem_cons_self)) (ih fun b' hb' => hl b' (List.mem_cons_of_mem b hb'))
    apply weaken (le_refl _) _ h
    simp [Nat.add_mul]
    omega

private theorem len_bigOr_ofFn {D r a n : ℕ} {f : Fin n → Builder}
    (h : ∀ i, SizeOK D r a (f i)) : SizeOK D r (n * (a + 1) + 1) (bigOr (List.ofFn f)) := by
  have hh : ∀ b ∈ List.ofFn f, SizeOK D r a b := by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact h i
  simpa using len_bigOr hh

private theorem len_bigAnd_ofFn {D r a n : ℕ} {f : Fin n → Builder}
    (h : ∀ i, SizeOK D r a (f i)) : SizeOK D r (n * (a + 1) + 1) (bigAnd (List.ofFn f)) := by
  have hh : ∀ b ∈ List.ofFn f, SizeOK D r a b := by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact h i
  simpa using len_bigAnd hh

private theorem len_exVSn {D r a m : ℕ} {k : (ℕ → ℕ) → Builder}
    (hk : ∀ X, (∀ i, LevelOK D (X i)) → SizeOK D r a (k X)) :
    SizeOK D (r + m) (a + m) (exVSn m k) := by
  induction m generalizing k with
  | zero => simp only [Nat.add_zero, exVSn]; exact hk _ (fun _ => levelOfLe (Nat.zero_le _))
  | succ m ih =>
    simp only [exVSn, ← Nat.add_assoc]
    apply len_exVS
    intro x hx
    apply ih
    intro xs hxs
    apply hk
    intro i
    split
    · exact hx
    · exact hxs _

private theorem sizeOK_apply {D r k : ℕ} {b : Builder}
    (h : SizeOK D r k b) (d : ℕ × ℕ) (hd : d.1+d.2+r≤D) :
    (b d).length ≤ k*(4*D+25) := h d hd

attribute [irreducible] SizeOK LevelOK

private theorem leaf_mem {D x X : ℕ} (hx : LevelOK D x) (hX : LevelOK D X) :
    SizeOK D 0 1 (memV x X) := len_mem hx hX
private theorem leaf_adj {D x y : ℕ} (hx : LevelOK D x) (hy : LevelOK D y) :
    SizeOK D 0 1 (adj x y) := len_adj hx hy
private theorem leaf_eq {D x y : ℕ} (hx : LevelOK D x) (hy : LevelOK D y) :
    SizeOK D 0 1 (eqV x y) := len_eq hx hy


private theorem len_subset {D Y P : ℕ} (hY : LevelOK D Y) (hP : LevelOK D P) :
    SizeOK D 1 4 (subset Y P) := by
  unfold subset
  apply len_allV
  intro x hx
  exact len_imp (leaf_mem hx hY) (leaf_mem hx hP)

private theorem len_conn {D P : ℕ} (hP : LevelOK D P) : SizeOK D 3 40 (conn P) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold conn
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    exact len_subset (by assumption) hP
  · omega
  · omega

private theorem len_deg1 {D x P : ℕ} (hx : LevelOK D x) (hP : LevelOK D P) :
    SizeOK D 2 20 (deg1 x P) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold deg1
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
  · omega
  · omega

private theorem len_deg2 {D x P : ℕ} (hx : LevelOK D x) (hP : LevelOK D P) :
    SizeOK D 3 30 (deg2 x P) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold deg2
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
  · omega
  · omega

private theorem len_path {D P s t : ℕ} (hP : LevelOK D P) (hs : LevelOK D s) (ht : LevelOK D t) :
    SizeOK D 4 150 (path P s t) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold path
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    all_goals first | with_reducible exact len_conn hP | with_reducible exact len_deg1 (by assumption) hP | with_reducible exact len_deg2 (by assumption) hP
  · omega
  · omega

private theorem len_part {D N : ℕ} (X : ℕ → ℕ) (hX : ∀ i, LevelOK D (X i)) :
    SizeOK D 1 (N*(N*5+2)+2*N+4) (part N X) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold part
    apply len_allV
    intro a ha
    apply len_and
    · exact len_bigOr_ofFn (fun i => leaf_mem ha (hX i))
    · apply len_bigAnd_ofFn
      intro i
      apply len_bigAnd_ofFn
      intro j
      by_cases hij : i < j
      · simp only [if_pos hij]
        exact len_neg (len_and (leaf_mem ha (hX i)) (leaf_mem ha (hX j)))
      · simp only [if_neg hij]
        exact weaken (le_refl _) (by decide) (len_tt D 0)
  · omega
  · ring_nf
    omega

private theorem len_adm {D N : ℕ} (X : ℕ → ℕ) (hX : ∀ i, LevelOK D (X i)) :
    SizeOK D 2 (30*N+1) (adm N X) := by
  have h : ∀ i : Fin N, SizeOK D 2 29 (allV fun x => allV fun y =>
      imp (and (memV x (X i)) (adj x y))
        (or (memV y (X ((i + N - 1) % N))) (or (memV y (X i)) (memV y (X ((i + 1) % N)))))) := by
    intro i
    refine' weaken _ _ _
    rotate_left 4
    · (repeat' first
         | with_reducible apply leaf_mem
         | with_reducible apply leaf_adj
         | with_reducible apply leaf_eq
         | with_reducible apply len_neg
         | with_reducible apply len_and_max
         | with_reducible apply len_or_max
         | with_reducible apply len_imp_max
         | with_reducible apply len_exV
         | with_reducible apply len_exVS
         | with_reducible apply len_allV
         | with_reducible apply len_allVS
         | (show LevelOK _ _; assumption)
         | (with_reducible intro)) <;> exact hX _
    · omega
    · omega
  simpa [adm, Nat.mul_comm] using len_bigAnd_ofFn h

private theorem len_orient {D N P t : ℕ} (X : ℕ → ℕ)
    (hP : LevelOK D P) (ht : LevelOK D t) (hX : ∀ i, LevelOK D (X i)) :
    SizeOK D 2 (4*N+30) (orient N P t X) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold orient
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    apply len_bigOr_ofFn
    intro i
    exact len_and (leaf_mem (by assumption) (hX i)) (leaf_mem (by assumption) (hX _))
  · omega
  · omega

private theorem len_certSP {D N P s t : ℕ}
    (hP : LevelOK D P) (hs : LevelOK D s) (ht : LevelOK D t) :
    SizeOK D (N+4) (N*(N*5+2)+50*N+300) (Builder.certSP N P s t) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold Builder.certSP
    apply len_and_max (len_path hP hs ht)
    apply len_exVSn
    intro X hX
    exact len_and_max (len_part X hX) (len_and_max (len_adm X hX) (len_orient X hP ht hX))
  · omega
  · ring_nf
    omega

private theorem len_cycle {D C : ℕ} (hC : LevelOK D C) :
    SizeOK D 4 80 (cycle C) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold cycle
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    all_goals first | with_reducible exact len_conn hC | with_reducible exact len_deg2 (by assumption) hC
  · omega
  · omega

private theorem len_arc {D C P a b : ℕ}
    (hC : LevelOK D C) (hP : LevelOK D P) (ha : LevelOK D a) (hb : LevelOK D b) :
    SizeOK D 4 155 (arc C P a b) :=
  len_and_max (len_path hP ha hb) (len_subset hP hC)

private theorem len_isometric {D M C : ℕ} (hC : LevelOK D C) :
    SizeOK D (M+8) (M*(M*5+2)+50*M+600) (isometric M C) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold isometric
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    all_goals first | with_reducible exact len_cycle hC | with_reducible exact len_arc hC (by assumption) (by assumption) (by assumption) |
      exact len_certSP (by assumption) (by assumption) (by assumption)
  · omega
  · omega

private theorem len_forw {D P a b r z : ℕ}
    (hP : LevelOK D P) (ha : LevelOK D a) (hb : LevelOK D b)
    (hr : LevelOK D r) (hz : LevelOK D z) :
    SizeOK D 3 80 (forw P a b r z) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold forw
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    exact len_subset (by assumption) hP
  · omega
  · omega

private theorem len_eps {D P a b r z : ℕ} (j : ℤ)
    (hP : LevelOK D P) (ha : LevelOK D a) (hb : LevelOK D b)
    (hr : LevelOK D r) (hz : LevelOK D z) :
    SizeOK D 3 163 (eps P a b r z j) := by
  unfold eps
  split
  · exact weaken (le_refl _) (by decide) (len_forw hP ha hb hr hz)
  · split
    · exact weaken (le_refl _) (by decide) (len_forw hP ha hb hz hr)
    · exact len_and (len_neg (len_forw hP ha hb hr hz)) (len_neg (len_forw hP ha hb hz hr))

private theorem len_beta {D P s t Q u v r z : ℕ} (η : Bool) (j : ℤ)
    (hP : LevelOK D P) (hs : LevelOK D s) (ht : LevelOK D t)
    (hQ : LevelOK D Q) (hu : LevelOK D u) (hv : LevelOK D v)
    (hr : LevelOK D r) (hz : LevelOK D z) :
    SizeOK D 3 2953 (beta η j P s t Q u v r z) := by
  let f := fun h k : ℤ =>
    if (if η then h - k else h + k) = j then
      some (and (eps P s t r z h) (eps Q u v r z k))
    else none
  let xs := ([-1,0,1] : List ℤ)
  let l := xs.flatMap fun h => xs.filterMap (f h)
  have hlen : l.length ≤ 9 := by
    have h₁ (h : ℤ) := List.length_filterMap_le (f h) xs
    change (xs.flatMap fun h => xs.filterMap (f h)).length ≤ 9
    simp only [xs, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
      List.length_cons] at *
    have := h₁ (-1)
    have := h₁ 0
    have := h₁ 1
    omega
  have hsize : ∀ b ∈ l, SizeOK D 3 327 b := by
    intro b hb
    obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hh
    by_cases he : (if η then h - k else h + k) = j
    · simp only [f, if_pos he, Option.some.injEq] at hk
      subst b
      exact len_and (len_eps h hP hs ht hr hz) (len_eps k hQ hu hv hr hz)
    · simp [f, he] at hk
  change SizeOK D 3 2953 (bigOr l)
  exact weaken (le_refl _) (by omega) (len_bigOr hsize)

private theorem len_diff {D N r z : ℕ} (X : ℕ → ℕ)
    (hX : ∀ i, LevelOK D (X i)) (hr : LevelOK D r) (hz : LevelOK D z) (j : ℤ) :
    SizeOK D 0 (4*N+1) (diff N X r z j) := by
  unfold diff
  simpa [Nat.mul_comm] using len_bigOr_ofFn (fun i =>
    len_and (leaf_mem hr (hX i)) (leaf_mem hz (hX ((((i : ℕ) : ℤ) + j) % N).toNat)))

private theorem len_mapOr {α : Type} {D d k : ℕ} {f : α → Builder} {l : List α}
    (h : ∀ a, SizeOK D d k (f a)) :
    SizeOK D d (l.length*(k+1)+1) (bigOr (l.map f)) := by
  have hh : ∀ b ∈ l.map f, SizeOK D d k b := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact h x
  simpa using len_bigOr hh

private theorem len_wind {D N C P s t Q u v : ℕ} (η : Bool)
    (hC : LevelOK D C) (hP : LevelOK D P) (hs : LevelOK D s) (ht : LevelOK D t)
    (hQ : LevelOK D Q) (hu : LevelOK D u) (hv : LevelOK D v) :
    SizeOK D (N+5) (N*(N*5+2)+100*N+20000) (wind η N C P s t Q u v) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold wind
    apply len_exVSn
    intro X hX
    apply len_and_max (len_part X hX)
    apply len_allV
    intro r hr
    apply len_allV
    intro z hz
    apply len_imp_max (leaf_adj hr hz)
    apply len_and_max (len_mapOr (fun j => len_diff X hX hr hz j))
    apply len_imp_max (len_and (leaf_mem hr hC) (leaf_mem hz hC))
    apply len_mapOr
    intro j
    exact len_and_max (len_beta η j hP hs ht hQ hu hv hr hz) (len_diff X hX hr hz j)
  · omega
  · simp only [List.length_cons, List.length_nil]
    ring_nf
    omega

private theorem len_eqLen {D N C P s t Q u v : ℕ}
    (hC : LevelOK D C) (hP : LevelOK D P) (hs : LevelOK D s) (ht : LevelOK D t)
    (hQ : LevelOK D Q) (hu : LevelOK D u) (hv : LevelOK D v) :
    SizeOK D (N+5) (2*(N*(N*5+2)+100*N+20000)+1) (eqLen N C P s t Q u v) := by
  have h := len_or (len_wind (N := N) true hC hP hs ht hQ hu hv) (len_wind (N := N) false hC hP hs ht hQ hu hv)
  simpa [eqLen, Nat.two_mul] using h

private theorem len_certEqGC {D M C x y u v : ℕ}
    (hC : LevelOK D C) (hx : LevelOK D x) (hy : LevelOK D y)
    (hu : LevelOK D u) (hv : LevelOK D v) :
    SizeOK D (2*M+10) (70*M*M+700*M+50000) (Builder.certEqGC M C x y u v) := by
  refine' weaken _ _ _
  rotate_left 4
  · unfold Builder.certEqGC
    repeat' first
      | with_reducible apply leaf_mem
      | with_reducible apply leaf_adj
      | with_reducible apply leaf_eq
      | with_reducible apply len_neg
      | with_reducible apply len_and_max
      | with_reducible apply len_or_max
      | with_reducible apply len_imp_max
      | with_reducible apply len_exV
      | with_reducible apply len_exVS
      | with_reducible apply len_allV
      | with_reducible apply len_allVS
      | (show LevelOK _ _; assumption)
      | (with_reducible intro)
    all_goals first
      | with_reducible exact len_isometric hC
      | with_reducible exact len_arc hC (by assumption) (by assumption) (by assumption)
      | with_reducible exact len_certSP (by assumption) (by assumption) (by assumption)
      | with_reducible exact len_eqLen hC (by assumption) hx hy (by assumption) hu hv
  · omega
  · ring_nf
    omega

/-- Polynomial bit-length of the literal guarded-equidistance certificate,
with captured free levels budgeted by their code lengths. -/
theorem certEqGC_length_bound {D M C x y u v dV dS : ℕ}
    (hC : LevelOK D C) (hx : LevelOK D x) (hy : LevelOK D y)
    (hu : LevelOK D u) (hv : LevelOK D v)
    (hD : dV + dS + (2*M+10) ≤ D) :
    (MetricMSO.certEqGC M C x y u v dV dS).length ≤
      (70*M*M+700*M+50000)*(4*D+25) :=
  sizeOK_apply (len_certEqGC hC hx hy hu hv) (dV,dS) hD

/-- Explicit cubic bound for the closed canonical five-variable context. -/
theorem certEqGC_canonical_length (M : ℕ) :
    (MetricMSO.certEqGC M 0 0 1 2 3 4 1).length ≤ 5000000 * (M+1)^3 := by
  apply le_trans (certEqGC_length_bound (D := 2*M+15)
    (levelOfLe (by omega)) (levelOfLe (by omega)) (levelOfLe (by omega))
    (levelOfLe (by omega)) (levelOfLe (by omega)) (by omega))
  ring_nf
  omega

private theorem levelOfEncodedLength {D x : ℕ} (h : (encodeNat x).length ≤ D) :
    LevelOK D x := by
  unfold LevelOK
  omega

/-- Polynomial bound in the source atom's *bit-length*, not the magnitudes of
its free variable levels. This is the bound needed by the recursive translation. -/
theorem certEqGC_atom_length (M C x y u v dV dS : ℕ) :
    (MetricMSO.certEqGC M C x y u v dV dS).length ≤
      5000000 * ((Formula.eqgc C x y u v).length + M + dV + dS + 1)^3 := by
  let A := (Formula.eqgc C x y u v).length
  let D := A + 2*M + dV + dS + 10
  have hA : A = 5 + (encodeNat C).length + (encodeNat x).length +
      (encodeNat y).length + (encodeNat u).length + (encodeNat v).length := by
    simp [A, Formula.length, Formula.encode, Formula.tag, Nat.add_assoc]
  have hD : dV+dS+(2*M+10)≤D := by dsimp [D]; omega
  have hbase : (MetricMSO.certEqGC M C x y u v dV dS).length ≤
      (70*M*M+700*M+50000)*(4*D+25) := by
    apply certEqGC_length_bound
    all_goals first | exact hD | apply levelOfEncodedLength; dsimp [D]; omega
  apply hbase.trans
  dsimp [D]
  change (70*M*M+700*M+50000)*(4*(A+2*M+dV+dS+10)+25) ≤
    5000000 * (A+M+dV+dS+1)^3
  ring_nf
  omega

/-- Explicit cubic bound for the canonical shortest-path certificate. -/
theorem certSP_canonical_length (M : ℕ) :
    (MetricMSO.certSP M 0 0 1 2 1).length ≤ 20000*(M+1)^3 := by
  have h : 2+1+(M+4)≤M+7 := by omega
  apply le_trans (sizeOK_apply
    (len_certSP (D := M+7) (N := M) (P := 0) (s := 0) (t := 1)
      (levelOfLe (by omega)) (levelOfLe (by omega)) (levelOfLe (by omega))) (2,1) h)
  ring_nf
  omega

/-- The companion shortest-path atom-bit-length bound for recursive substitution. -/
theorem certSP_atom_length (M P s t dV dS : ℕ) :
    (MetricMSO.certSP M P s t dV dS).length ≤
      20000 * ((Formula.sp P s t).length + M + dV + dS + 1)^3 := by
  let A := (Formula.sp P s t).length
  let D := A+M+dV+dS+4
  have hA : A = 5+(encodeNat P).length+(encodeNat s).length+(encodeNat t).length := by
    simp [A, Formula.length, Formula.encode, Formula.tag, Nat.add_assoc]
  have hD : dV+dS+(M+4)≤D := by dsimp [D]; omega
  have hb : SizeOK D (M+4) (M*(M*5+2)+50*M+300) (Builder.certSP M P s t) := by
    apply len_certSP
    all_goals apply levelOfEncodedLength; dsimp [D]; omega
  apply le_trans (sizeOK_apply hb (dV,dS) hD)
  dsimp [D]
  change (M*(M*5+2)+50*M+300)*(4*(A+M+dV+dS+4)+25) ≤
    20000*((A+M+dV+dS+1)^3)
  ring_nf
  omega


end Builder
end MetricMSO

end


section

/-! Helpers for the integer-potential characterization of equal-length
arcs in Chakraborty–Ordyniak–Siebertz, arXiv:2610.41974, Lemma 4.1. -/
namespace MetricMSO
namespace ArcPotential

open SimpleGraph
open scoped BigOperators

private theorem eq_of_mem_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : f a = f b) :
    a = b := (List.nodup_map_iff_inj_on h.of_map).mp h a ha b hb hab

private theorem cycleUniqueStart {V : Type} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {a b : G.Dart} (ha : a ∈ c.darts) (hb : b ∈ c.darts) (h : a.fst = b.fst) :
    a = b := by
  apply eq_of_mem_of_map_nodup (f := fun d => d.fst) _ ha hb h
  rw [c.map_fst_darts]
  exact c.tail_support_perm_dropLast_support.nodup_iff.mp hc.support_nodup

private theorem cycleUniqueEnd {V : Type} {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    {a b : G.Dart} (ha : a ∈ c.darts) (hb : b ∈ c.darts) (h : a.snd = b.snd) :
    a = b := by
  apply eq_of_mem_of_map_nodup (f := fun d => d.snd) _ ha hb h
  exact c.map_snd_darts ▸ hc.support_nodup

private theorem allDartsSameOrientation {V : Type} {G : SimpleGraph V}
    {v a b : V} {c : G.Walk v v} (hc : c.IsCycle) (p : G.Walk a b)
    (hp : p.IsPath)
    (hm : ∀ d ∈ p.darts, d ∈ c.darts ∨ d.symm ∈ c.darts) :
    (∀ d ∈ p.darts, d ∈ c.darts) ∨ (∀ d ∈ p.darts, d.symm ∈ c.darts) := by
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons a b z h q ih =>
    have htail := hp.of_cons
    rw [Walk.darts_cons] at hm ⊢
    let d : G.Dart := ⟨⟨a, b⟩, h⟩
    have hd := hm d (List.mem_cons_self)
    have hor := ih htail (fun w hw => hm w (List.mem_cons_of_mem _ hw))
    rcases hd with hd | hd <;> rcases hor with hq | hq
    · exact Or.inl (fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ hd) (hq w))
    · left
      cases q with
      | nil =>
        simpa only [Walk.darts_nil, List.not_mem_nil, or_false, List.mem_cons]
          using (fun (w : G.Dart) (hw : w = d) => hw ▸ hd)
      | @cons b e z hb q =>
        exfalso
        let w : G.Dart := ⟨⟨b, e⟩, hb⟩
        have hw : w.symm ∈ c.darts := hq w (by simp [w])
        have he : a = e := congrArg (fun k : G.Dart => k.fst)
          (cycleUniqueEnd hc hd hw rfl)
        exact (hp.support_nodup.notMem (by simp [he])).elim
    · right
      cases q with
      | nil =>
        simpa only [Walk.darts_nil, List.not_mem_nil, or_false, List.mem_cons]
          using (fun (w : G.Dart) (hw : w = d) => hw ▸ hd)
      | @cons b e z hb q =>
        exfalso
        let w : G.Dart := ⟨⟨b, e⟩, hb⟩
        have hw : w ∈ c.darts := hq w (by simp [w])
        have he : a = e := congrArg (fun k : G.Dart => k.snd)
          (cycleUniqueStart hc hd hw rfl)
        exact (hp.support_nodup.notMem (by simp [he])).elim
    · exact Or.inr (fun w hw => (List.mem_cons.mp hw).elim (fun he => he ▸ hd) (hq w))

section
variable {V : Type} {G : SimpleGraph V} {v a b : V}
  {c : G.Walk v v} {p : G.Walk a b}

private theorem mem_or_symm_mem_of_edge_mem (d : G.Dart)
    (hd : d.edge ∈ c.edges) : d ∈ c.darts ∨ d.symm ∈ c.darts := by
  obtain ⟨d', hd', he⟩ := List.mem_map.mp hd
  rcases (dart_edge_eq_iff d' d).mp he with h | h
  · exact Or.inl (h ▸ hd')
  · exact Or.inr (h ▸ hd')

private theorem not_symm_mem_of_mem (p : G.Walk a b) (hp : p.IsTrail)
    {d : G.Dart} (hd : d ∈ p.darts) : d.symm ∉ p.darts := by
  intro hs
  exact d.symm_ne (eq_of_mem_of_map_nodup hp.edges_nodup hs hd (by simp))

private theorem arcDartMemOrReverse [DecidableEq V] {C : Finset V} (hp : IsArc C p)
    (hchord : ∀ u ∈ C, ∀ w ∈ C, G.Adj u w → s(u, w) ∈ c.edges) :
    ∀ d ∈ p.darts, d ∈ c.darts ∨ d.symm ∈ c.darts := by
  intro d hd
  exact mem_or_symm_mem_of_edge_mem d (hchord d.fst (hp.2 _
    (p.dart_fst_mem_support_of_mem_darts hd)) d.snd
    (hp.2 _ (p.dart_snd_mem_support_of_mem_darts hd)) d.adj)

private theorem mem_prod_iff (p : G.Walk a b) (d : G.Dart) :
    d.toProd ∈ p.darts.map (·.toProd) ↔ d ∈ p.darts := by
  simp [Dart.toProd_injective.eq_iff]

open Classical in
private theorem arcEps_dart (p : G.Walk a b) (d : G.Dart) :
    arcEps p d.fst d.snd =
      if d ∈ p.darts then 1 else if d.symm ∈ p.darts then -1 else 0 := by
  classical
  have h1 : (d.fst, d.snd) ∈ p.darts.map (·.toProd) ↔ d ∈ p.darts := by
    simpa using mem_prod_iff p d
  have h2 : (d.snd, d.fst) ∈ p.darts.map (·.toProd) ↔ d.symm ∈ p.darts := by
    simpa [Dart.symm, Prod.swap] using mem_prod_iff p d.symm
  simp [arcEps, h1, h2]

private theorem arcEps_antisymm (p : G.Walk a b) (hp : p.IsTrail) (d : G.Dart) :
    arcEps p d.symm.fst d.symm.snd = -arcEps p d.fst d.snd := by
  classical
  rw [arcEps_dart, arcEps_dart, Dart.symm_symm]
  by_cases hd : d ∈ p.darts
  · simp [hd, not_symm_mem_of_mem p hp hd]
  · by_cases hs : d.symm ∈ p.darts <;> simp [hd, hs]

private noncomputable def dartCount (p : G.Walk a b) (d : G.Dart) : ℤ :=
  open Classical in if d ∈ p.darts then 1 else 0

private theorem dartCount_cases (p : G.Walk a b) (d : G.Dart) :
    dartCount p d = 0 ∨ dartCount p d = 1 := by
  classical
  simp only [dartCount]
  split <;> simp

private theorem arcEps_forward (hc : c.IsCycle)
    (hf : ∀ d ∈ p.darts, d ∈ c.darts) {d : G.Dart} (hd : d ∈ c.darts) :
    arcEps p d.fst d.snd = dartCount p d := by
  have hn : d.symm ∉ p.darts := fun hm => not_symm_mem_of_mem c hc.isTrail hd (hf _ hm)
  classical
  simp [arcEps_dart, dartCount, hn]

private theorem arcEps_backward (hc : c.IsCycle)
    (hf : ∀ d ∈ p.darts, d.symm ∈ c.darts) {d : G.Dart} (hd : d ∈ c.darts) :
    arcEps p d.fst d.snd = -dartCount p.reverse d := by
  have hn : d ∉ p.darts := fun hm => not_symm_mem_of_mem c hc.isTrail hd (hf _ hm)
  classical
  by_cases hs : d.symm ∈ p.darts <;>
    simp [arcEps_dart, dartCount, hn, hs]

private theorem dartCount_sum [DecidableEq V] (hp : p.IsPath) (hf : ∀ d ∈ p.darts, d ∈ c.darts) :
    (open Classical in ∑ d ∈ c.darts.toFinset, dartCount p d) = (p.length : ℤ) := by
  classical
  have heq : c.darts.toFinset.filter (· ∈ p.darts) = p.darts.toFinset := by
    ext d
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨And.right, fun h => ⟨hf _ h, h⟩⟩
  calc
    _ = ∑ d ∈ c.darts.toFinset, (if d ∈ p.darts then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d ∈ p.darts <;> simp [dartCount, h]
    _ = ∑ _ ∈ c.darts.toFinset.filter (· ∈ p.darts), (1 : ℤ) :=
      (Finset.sum_filter _ _).symm
    _ = _ := by
      simp [heq, List.toFinset_card_of_nodup (Walk.darts_nodup_of_support_nodup hp.support_nodup)]

end

section
variable {V : Type} {G : SimpleGraph V} {v : V} (c : G.Walk v v)

private theorem cycleVert_inj (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (he : c.getVert i = c.getVert j) :
    i = j := by
  have hlen : c.support.dropLast.length = c.length := by
    simp [Walk.length_support]
  have hi' : i < c.support.dropLast.length := hlen ▸ hi
  have hj' : j < c.support.dropLast.length := hlen ▸ hj
  apply (hc.nodup_dropLast_support.getElem_inj_iff (hi := hi') (hj := hj')).mp
  simpa only [List.getElem_dropLast, ← Walk.getVert_eq_support_getElem c hi.le,
    ← Walk.getVert_eq_support_getElem c hj.le] using he

private theorem cycleDarts_nodup (hc : c.IsCycle) : c.darts.Nodup :=
  hc.isTrail.edges_nodup.of_map _

private theorem prefix_add {α : Type} (l : List α) (F : α → ℤ) (i : ℕ)
    (hi : i < l.length) :
    ((l.take (i + 1)).map F).sum = ((l.take i).map F).sum + F l[i] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

private theorem cycleGradient (hc : c.IsCycle) (F : G.Dart → ℤ)
    (hsum : (c.darts.map F).sum = 0) :
    ∃ q : V → ℤ, ∀ d ∈ c.darts, q d.snd - q d.fst = F d := by
  classical
  let hasIndex (x : V) := ∃ i : Fin c.length, c.getVert i = x
  let q : V → ℤ := fun x =>
    if h : hasIndex x then ((c.darts.take (Classical.choose h).val).map F).sum else 0
  have q_on (i : ℕ) (hi : i < c.length) :
      q (c.getVert i) = ((c.darts.take i).map F).sum := by
    have h : hasIndex (c.getVert i) := ⟨⟨i, hi⟩, rfl⟩
    have he : (Classical.choose h).val = i :=
      cycleVert_inj c hc (Classical.choose h).isLt hi (Classical.choose_spec h)
    simp only [q, dif_pos h, he]
  have q_end :
      q (c.getVert c.length) = ((c.darts.take c.length).map F).sum := by
    rw [Walk.getVert_length, List.take_of_length_le (by simp [Walk.length_darts]), hsum]
    simpa [Walk.getVert_zero] using q_on 0 (by
      have h := hc.not_nil
      exact Walk.not_nil_iff_lt_length.mp h)
  refine ⟨q, fun d hd => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hi' : i < c.length := by simpa [Walk.length_darts] using hi
  have h1 := q_on i hi'
  have h2 : q (c.getVert (i + 1)) = ((c.darts.take (i + 1)).map F).sum := by
    by_cases h : i + 1 < c.length
    · exact q_on (i + 1) h
    · have he : i + 1 = c.length := by omega
      simpa [he] using q_end
  have hf : c.darts[i].fst = c.getVert i := by rw [Walk.darts_getElem_eq_getVert]
  have hz : c.darts[i].snd = c.getVert (i + 1) := by rw [Walk.darts_getElem_eq_getVert]
  rw [hf, hz, h2, h1, prefix_add c.darts F i hi]
  omega

private theorem walkGradientSum {a b : V} (p : G.Walk a b) (q : V → ℤ) :
    (p.darts.map fun d => q d.snd - q d.fst).sum = q b - q a := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    omega

end

section
variable {V : Type} {G : SimpleGraph V} {v a b : V}
  {c : G.Walk v v} {p : G.Walk a b}

private theorem orientedCount [DecidableEq V] {C : Finset V} (hc : c.IsCycle) (hp : IsArc C p)
    (he : ∀ u ∈ C, ∀ w ∈ C, G.Adj u w → s(u, w) ∈ c.edges) :
    ∃ e : Bool, ∃ f : G.Dart → ℤ,
      (∀ d, f d = 0 ∨ f d = 1) ∧
      (open Classical in (∑ d ∈ c.darts.toFinset, f d) = ↑p.length) ∧
      (∀ d ∈ c.darts, arcEps p d.fst d.snd = if e then f d else -f d) := by
  classical
  obtain h | h := allDartsSameOrientation hc p hp.1 (arcDartMemOrReverse hp he)
  · refine ⟨true, dartCount p, dartCount_cases p, dartCount_sum hp.1 h, ?_⟩
    exact fun d hd => arcEps_forward hc h hd
  · have hrev : ∀ d ∈ p.reverse.darts, d ∈ c.darts := by
      intro d hd
      simpa using h d.symm (Walk.mem_darts_reverse.mp hd)
    refine ⟨false, dartCount p.reverse, dartCount_cases p.reverse, ?_, ?_⟩
    · simpa using dartCount_sum hp.1.reverse hrev
    · exact fun d hd => arcEps_backward hc h hd

open Classical in
private theorem sum_eps [DecidableEq V]
    (e : Bool) (f : G.Dart → ℤ)
    (hs : (∑ d ∈ c.darts.toFinset, f d) = ↑p.length)
    (hf : ∀ d ∈ c.darts, arcEps p d.fst d.snd = if e then f d else -f d) :
    (∑ d ∈ c.darts.toFinset, arcEps p d.fst d.snd) = if e then ↑p.length else -(p.length : ℤ) := by
  calc
    _ = ∑ d ∈ c.darts.toFinset, (if e then f d else -f d) :=
      Finset.sum_congr rfl (fun d hd => hf d (List.mem_toFinset.mp hd))
    _ = _ := by cases e <;> simp [Finset.sum_neg_distrib, hs]

private theorem arcBeta_antisymm {u w : V} (q : G.Walk u w)
    (hp : p.IsPath) (hq : q.IsPath) (eta : Bool) (d : G.Dart) :
    arcBeta eta p q d.symm.fst d.symm.snd = -arcBeta eta p q d.fst d.snd := by
  unfold arcBeta
  rw [arcEps_antisymm p hp.isTrail, arcEps_antisymm q hq.isTrail]
  cases eta <;> simp <;> omega

end

end ArcPotential
end MetricMSO

open SimpleGraph MetricMSO MetricMSO.ArcPotential
open scoped BigOperators

/-- Formalization of Chakraborty–Ordyniak–Siebertz, arXiv:2610.41974, Lemma 4.1. -/
theorem MetricMSO.fpt16_local_4_1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hC : IsCycleSet G C) {s t u v : V} (P : G.Walk s t) (Q : G.Walk u v)
    (hP : IsArc C P) (hQ : IsArc C Q) :
    (P.length = Q.length ↔ ∃ (η : Bool) (q : V → ℤ), ∀ r ∈ C, ∀ z ∈ C, G.Adj r z →
      q z - q r = arcBeta η P Q r z) ∧
    (P.length = Q.length → ∃ (η : Bool) (q : V → ℤ), (∀ r ∈ C, ∀ z ∈ C, G.Adj r z →
      q z - q r = arcBeta η P Q r z) ∧ ∀ r ∈ C, ∀ z ∈ C, G.Adj r z → |q z - q r| ≤ 1) := by
  classical
  obtain ⟨base, c, hc, hsupport, hchord⟩ := hC
  obtain ⟨ep, fp, hfp, hsumP, hpSgn⟩ := orientedCount hc hP hchord
  obtain ⟨eq, fq, hfq, hsumQ, hqSgn⟩ := orientedCount hc hQ hchord
  have sumA := sum_eps ep fp hsumP hpSgn
  have sumB := sum_eps eq fq hsumQ hqSgn
  have allSum (eta : Bool) : (∑ d ∈ c.darts.toFinset, arcBeta eta P Q d.fst d.snd) =
      if eta then (if ep then (P.length : ℤ) else -(P.length : ℤ)) -
        (if eq then (Q.length : ℤ) else -(Q.length : ℤ))
      else (if ep then (P.length : ℤ) else -(P.length : ℤ)) +
        (if eq then (Q.length : ℤ) else -(Q.length : ℤ)) := by
    cases eta <;> simp [arcBeta, Finset.sum_sub_distrib, Finset.sum_add_distrib, sumA, sumB]
  have forward (hequal : P.length = Q.length) :
      ∃ (η : Bool) (q : V → ℤ), (∀ r ∈ C, ∀ z ∈ C, G.Adj r z →
        q z - q r = arcBeta η P Q r z) ∧ ∀ r ∈ C, ∀ z ∈ C, G.Adj r z → |q z - q r| ≤ 1 := by
    let eta : Bool := ep == eq
    have sumzero : (∑ d ∈ c.darts.toFinset, arcBeta eta P Q d.fst d.snd) = 0 := by
      rw [allSum]
      cases ep <;> cases eq <;> simp [eta, hequal]
    have unitBound (d : G.Dart) (hd : d ∈ c.darts) : |arcBeta eta P Q d.fst d.snd| ≤ 1 := by
      obtain p0 | p1 := hfp d <;> obtain q0 | q1 := hfq d <;>
        cases ep <;> cases eq <;>
        simp [eta, arcBeta, hpSgn d hd, hqSgn d hd, *]
    obtain ⟨q, hq⟩ := cycleGradient c hc (fun d => arcBeta eta P Q d.fst d.snd)
      (by rw [← List.sum_toFinset (fun d => arcBeta eta P Q d.fst d.snd) (cycleDarts_nodup c hc)]; exact sumzero)
    have extend (r : V) (hr : r ∈ C) (z : V) (hz : z ∈ C) (h : G.Adj r z) :
        q z - q r = arcBeta eta P Q r z ∧ |q z - q r| ≤ 1 := by
      let d : G.Dart := ⟨⟨r, z⟩, h⟩
      obtain hd | hd := mem_or_symm_mem_of_edge_mem d (hchord r hr z hz h)
      · exact ⟨hq d hd, (hq d hd).symm ▸ unitBound d hd⟩
      · have hgrad : q r - q z = -arcBeta eta P Q r z := by
          have hh := hq d.symm hd
          rw [arcBeta_antisymm Q hP.1 hQ.1 eta d] at hh
          exact hh
        have hb : |arcBeta eta P Q r z| ≤ 1 := by
          have hh := unitBound d.symm hd
          rw [arcBeta_antisymm Q hP.1 hQ.1 eta d, abs_neg] at hh
          exact hh
        have hpos : q z - q r = arcBeta eta P Q r z := by omega
        exact ⟨hpos, hpos.symm ▸ hb⟩
    exact ⟨eta, q, fun r hr z hz h => (extend r hr z hz h).1,
      fun r hr z hz h => (extend r hr z hz h).2⟩
  refine ⟨⟨?_, ?_⟩, forward⟩
  · intro hl
    obtain ⟨eta, q, hq, _⟩ := forward hl
    exact ⟨eta, q, hq⟩
  · rintro ⟨eta, q, hq⟩
    have hs : (∑ d ∈ c.darts.toFinset, arcBeta eta P Q d.fst d.snd) = 0 := by
      calc
        _ = ∑ d ∈ c.darts.toFinset, (q d.snd - q d.fst) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdc : d ∈ c.darts := List.mem_toFinset.mp hd
          have hf : d.fst ∈ C := hsupport ▸ List.mem_toFinset.mpr (c.dart_fst_mem_support_of_mem_darts hdc)
          have hss : d.snd ∈ C := hsupport ▸ List.mem_toFinset.mpr (c.dart_snd_mem_support_of_mem_darts hdc)
          exact (hq _ hf _ hss d.adj).symm
        _ = 0 := by
          rw [List.sum_toFinset _ (cycleDarts_nodup c hc), walkGradientSum]
          simp
    rw [allSum] at hs
    cases ep <;> cases eq <;> cases eta <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;> omega


end


section

open MetricMSO
open FPTFoundation.Metric42

private theorem arcEps_abs_le_one {V : Type} {G : SimpleGraph V}
    {s t : V} (P : G.Walk s t) (a b : V) : |arcEps P a b| ≤ 1 := by
  unfold arcEps
  split <;> try decide
  split <;> decide

private theorem arcBeta_abs_le_two {V : Type} {G : SimpleGraph V}
    {s t u v : V} (P : G.Walk s t) (Q : G.Walk u v) (η : Bool) (a b : V) :
    |arcBeta η P Q a b| ≤ 2 := by
  have hp := abs_le.mp (arcEps_abs_le_one P a b)
  have hq := abs_le.mp (arcEps_abs_le_one Q a b)
  unfold arcBeta
  split <;> exact abs_le.mpr (by omega)

/-- Exact solution for the public MetricMSO Lemma 4.2 card. -/
theorem MetricMSO.fpt16_local_4_2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V)
    (hC : IsGeodesicCycleSet G C) {s t u v : V} (P : G.Walk s t) (Q : G.Walk u v)
    (hP : IsArc C P) (hQ : IsArc C Q) (N : ℕ) (hN : 4 < N) (hcbl : 2 * cbl G < N) :
    P.length = Q.length ↔ ∃ (η : Bool) (c : V → ZMod N),
      (∀ r z, G.Adj r z → ∃ j : ℤ, j ∈ ({-2, -1, 0, 1, 2} : Set ℤ) ∧ c z - c r = (j : ZMod N)) ∧
      (∀ r ∈ C, ∀ z ∈ C, G.Adj r z → c z - c r = ((arcBeta η P Q r z : ℤ) : ZMod N)) := by
  have h41 := MetricMSO.fpt16_local_4_1 G C hC.1 P Q hP hQ
  constructor
  · intro heq
    obtain ⟨η, q, hβ, hLip⟩ := h41.2 heq
    obtain ⟨x, p, _, hp, _⟩ := hC.1
    have hIso (a b : (C : Set V)) :
        (G.induce (C : Set V)).dist a b = G.dist a b :=
      hC.2 a a.property b b.property
    obtain ⟨c, hc, hcc⟩ := modular_certificate_of_cycle_potential C p hp hIso N
      (arcBeta η P Q) q hβ hLip
    exact ⟨η, c, hc, hcc⟩
  · rintro ⟨η, c, hc, hβ⟩
    have hsp : Submodule.span (ZMod 2) (shortVectors G (cbl G)) =
        Submodule.span (ZMod 2) (allCycleVectors G) :=
      shortest_spanning_length_attained G
    have hspan (a : V) (p : G.Walk a a) (hp : p.IsCycle) :
        edgeIndicator p ∈ Submodule.span (ZMod 2) (shortVectors G (cbl G)) := by
      rw [hsp]
      exact Submodule.subset_span ⟨a, p, hp, rfl⟩
    obtain ⟨q, hq⟩ := integer_potential_of_modular_certificate C (cbl G) N hN hcbl hspan
      c hc (arcBeta η P Q) (fun a _ b _ _ => arcBeta_abs_le_two P Q η a b) hβ
    exact h41.1.mpr ⟨η, q, hq⟩


end


section
namespace MetricMSO.SPSemantics

open Builder

set_option maxHeartbeats 800000 in
/-- The canonical path atom's exact semantic constraints before graph reconstruction. -/
theorem sat_path_scoped (I : Instance) (ρ : Env I.n) (P i j : ℕ)
    (A : Finset (Fin I.n)) (s t : Fin I.n)
    (hA : ρ.s[P]? = some A) (hi : ρ.v[i]? = some s) (hj : ρ.v[j]? = some t) :
    Sat I ρ (Builder.path P i j (ρ.v.length, ρ.s.length)) ↔
      (s = t ∧ A = {s}) ∨
      (s ≠ t ∧ s ∈ A ∧ t ∈ A ∧
        (∀ Y : Finset (Fin I.n), Y ⊆ A → Y.Nonempty → (∃ x ∈ A, x ∉ Y) →
          ∃ u ∈ Y, ∃ v ∈ A, v ∉ Y ∧ I.G.Adj u v) ∧
        (∀ x ∈ A,
          ((x = s ∨ x = t) → ∃ y ∈ A, I.G.Adj x y ∧ ∀ z ∈ A, I.G.Adj x z → z = y) ∧
          (x ≠ s ∧ x ≠ t → ∃ y z, y ≠ z ∧ y ∈ A ∧ z ∈ A ∧ I.G.Adj x y ∧ I.G.Adj x z ∧
            ∀ w ∈ A, I.G.Adj x w → w = y ∨ w = z))) := by
  classical
  have il := (List.getElem?_eq_some_iff.mp hi).choose
  have jl := (List.getElem?_eq_some_iff.mp hj).choose
  let D := ρ.v.length
  have connH := sat_conn (I := I) ρ P A hA
  have de1 (v : Fin I.n) :
      Sat I {ρ with v := ρ.v ++ [v]} (Builder.deg1 D P (D+1,ρ.s.length)) ↔
        ∃ y ∈ A, I.G.Adj v y ∧ ∀ z ∈ A, I.G.Adj v z → z = y := by
    simpa [D] using sat_deg1 (I := I) {ρ with v := ρ.v ++ [v]} D P v A (by simp [D]) hA
  have de2 (v : Fin I.n) :
      Sat I {ρ with v := ρ.v ++ [v]} (Builder.deg2 D P (D+1,ρ.s.length)) ↔
        ∃ y z, y ≠ z ∧ y ∈ A ∧ z ∈ A ∧ I.G.Adj v y ∧ I.G.Adj v z ∧
          ∀ w ∈ A, I.G.Adj v w → w = y ∨ w = z := by
    simpa [D] using sat_deg2 (I := I) {ρ with v := ρ.v ++ [v]} D P v A (by simp [D]) hA
  simp only [Builder.path, sat_or, sat_imp, sat_allV, Builder.and, Builder.neg, Sat]
  simp [connH, de1, de2, D, Builder.eqV, Builder.memV, Builder.atom, Sat, eq_comm,
    hi, hj, hA, List.getElem?_append_left il, List.getElem?_append_left jl]
  have sing : (∀ x : Fin I.n, (x ∈ A → s = x) ∧ (s = x → x ∈ A)) ↔ A = {s} := by
    rw [Finset.ext_iff]
    simp only [Finset.mem_singleton, eq_comm]
    exact forall_congr' fun _ => Iff.intro (fun ⟨h,k⟩ => ⟨h,k⟩) (fun h => ⟨h.mp,h.mpr⟩)
  rw [sing]

end MetricMSO.SPSemantics
namespace MetricMSO.SPSyntax

open SPSemantics

theorem sat_certSP_scoped (M : ℕ) (hM : 3 ≤ M)
    (I : Instance) (hG : cbl I.G < M) (ρ : Env I.n) (P i j : ℕ)
    (A : Finset (Fin I.n)) (s t : Fin I.n)
    (hA : ρ.s[P]? = some A) (hi : ρ.v[i]? = some s) (hj : ρ.v[j]? = some t) :
    Sat I ρ (MetricMSO.certSP M P i j ρ.v.length ρ.s.length) ↔
      IsShortestPathSet I.G A s t := by
  classical
  change Builder.Holds I ρ (Builder.certSP M P i j) ↔ _
  rw [Builder.holds_certSP_colors I ρ M P i j A t hA hj]
  rw [Builder.exists_colorWitness_iff_zmod I M (by omega) A t]
  change (Sat I ρ (Builder.path P i j (ρ.v.length,ρ.s.length)) ∧ UnitColorCertificate I.G A t M) ↔ _
  rw [sat_path_scoped I ρ P i j A s t hA hi hj]
  by_cases hst : s = t
  · subst t
    simp only [ne_eq, eq_self, true_and, not_true_eq_false, false_and, or_false, IsShortestPathSet]
    constructor
    · exact And.left
    · intro h
      subst A
      exact ⟨rfl, unitColorCertificate_singleton I.G s M⟩
  · simp only [ne_eq, hst, false_and, false_or, not_false_eq_true, true_and, IsShortestPathSet]
    rw [← cut_degree_color_iff_shortest hst hM hG]
    apply and_congr_left'
    constructor
    · rintro ⟨hs, ht, hc, hd⟩
      refine ⟨hs, ht, hc, (hd s hs).1 (Or.inl rfl), (hd t ht).1 (Or.inr rfl), ?_⟩
      intro x hx hxs hxt
      obtain ⟨y, z, hyz, hy, hz, hxy, hxz, hh⟩ := (hd x hx).2 ⟨hxs,hxt⟩
      exact ⟨y, hy, z, hz, hyz, hxy, hxz, hh⟩
    · rintro ⟨hs, ht, hc, hd1, hd2, hh⟩
      refine ⟨hs, ht, hc, ?_⟩
      intro x hx
      constructor
      · rintro (rfl | rfl)
        · exact hd1
        · exact hd2
      · rintro ⟨hxs, hxt⟩
        obtain ⟨y, hy, z, hz, hyz, hxy, hxz, h⟩ := hh x hx hxs hxt
        exact ⟨y,z,hyz,hy,hz,hxy,hxz,h⟩

end MetricMSO.SPSyntax


namespace MetricMSO.SPSemantics

open Builder

theorem path_binds_old_parameters (I : Instance) (ρ : Env I.n) (P i j : ℕ)
    (H : Sat I ρ (Builder.path P i j (ρ.v.length,ρ.s.length))) :
    ∃ A s t, ρ.s[P]? = some A ∧ ρ.v[i]? = some s ∧ ρ.v[j]? = some t := by
  classical
  rw [Builder.path, sat_or] at H
  rcases H with H | H
  · change Sat I ρ (.eqV i j) ∧ _ at H
    obtain ⟨a,b,ha,hb,hab⟩ := H.1
    subst b
    have hh := ((sat_allV ρ _ _).mp H.2) a
    have hi := (List.getElem?_eq_some_iff.mp ha).choose
    have hm : a ∈ (ρ.s[P]?.getD ∅) ∧ (ρ.s[P]?).isSome = true := by
      cases hs : ρ.s[P]? with
      | none => simp [Builder.and, sat_imp, Builder.eqV, Builder.memV, Builder.atom, Sat,
          hs, ha, List.getElem?_append_left hi] at hh
      | some A => simp [Builder.and, sat_imp, Builder.eqV, Builder.memV, Builder.atom, Sat,
          hs, ha, List.getElem?_append_left hi] at hh ⊢; tauto
    cases hs : ρ.s[P]? with
    | none => simp [hs] at hm
    | some A => exact ⟨A,a,a,rfl,ha,hb⟩
  · change _ ∧ Sat I ρ (.memV i P) ∧ Sat I ρ (.memV j P) ∧ _ at H
    obtain ⟨s,A,hi,hA,_⟩ := H.2.1
    obtain ⟨t,_,hj,_,_⟩ := H.2.2.1
    exact ⟨A,s,t,hA,hi,hj⟩

end MetricMSO.SPSemantics

namespace MetricMSO.SPSyntax

theorem sat_sp_iff_certSP (M : ℕ) (hM : 3 ≤ M)
    (I : Instance) (hG : cbl I.G < M) (ρ : Env I.n) (P i j : ℕ) :
    Sat I ρ (.sp P i j) ↔ Sat I ρ (certSP M P i j ρ.v.length ρ.s.length) := by
  constructor
  · rintro ⟨A,s,t,hA,hi,hj,H⟩
    exact (sat_certSP_scoped M hM I hG ρ P i j A s t hA hi hj).mpr H
  · intro H
    have hp : Sat I ρ (Builder.path P i j (ρ.v.length,ρ.s.length)) := H.1
    obtain ⟨A,s,t,hA,hi,hj⟩ := SPSemantics.path_binds_old_parameters I ρ P i j hp
    exact ⟨A,s,t,hA,hi,hj,(sat_certSP_scoped M hM I hG ρ P i j A s t hA hi hj).mp H⟩

end MetricMSO.SPSyntax


end


section

set_option autoImplicit false

namespace MetricMSO.SPSyntax
open SimpleGraph

/-- The local connectivity/degree condition of the published Cycle predicate
is exactly the published induced-cycle notion. -/
theorem cut_degree_iff_cycleSet {V : Type} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} :
    (C.Nonempty ∧ CutConnected G C ∧ (∀ x ∈ C, ExactlyTwoIn G C x)) ↔ IsCycleSet G C := by
  classical
  constructor
  · rintro ⟨⟨s,hs⟩,hconn,hdeg⟩
    let H := G.induce (C : Set V)
    let S : (C : Set V) := ⟨s,hs⟩
    have hH : H.Preconnected := (cutConnected_iff_preconnected_induced C).mp hconn
    have hn (x : (C : Set V)) : (H.neighborSet x).ncard = 2 := by
      obtain ⟨a,ha,b,hb,hab,hxa,hxb,hall⟩ := hdeg x x.property
      refine Set.ncard_eq_two.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab (congrArg Subtype.val h),?_⟩
      ext y
      change G.Adj x y ↔ y ∈ ({⟨a,ha⟩,⟨b,hb⟩} : Set (C : Set V))
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · exact fun h => (hall y y.property h).imp Subtype.ext Subtype.ext
      · rintro (rfl | rfl) <;> assumption
    have hcyc : H.IsCycles := fun {x} _ => hn x
    obtain ⟨p,hp,hpS⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := H.connectedComponentMk S) (v := S) (ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl)
      (Set.nonempty_of_ncard_ne_zero (by rw [hn S]; decide))
    have hpAll (x : (C : Set V)) : x ∈ p.support := by
      apply p.mem_verts_toSubgraph.mp
      rw [hpS,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
      exact hH x S
    let e := Embedding.induce (G := G) (C : Set V)
    refine ⟨s,p.map e.toHom,hp.map e.injective,?_ , ?_⟩
    · ext x
      change x ∈ (p.map e.toHom).support.toFinset ↔ x ∈ C
      rw [List.mem_toFinset,p.support_map]
      constructor
      · intro hx
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
        exact y.property
      · intro hx
        exact List.mem_map.mpr ⟨⟨x,hx⟩,hpAll ⟨x,hx⟩,rfl⟩
    · intro a ha b hb hab
      let A : (C : Set V) := ⟨a,ha⟩
      let B : (C : Set V) := ⟨b,hb⟩
      let : Fintype (C : Set V) := Fintype.ofFinite _
      have he : p.toSubgraph.Adj A B := (hp.adj_toSubgraph_iff_of_isCycles hcyc
        (p.mem_verts_toSubgraph.mpr (hpAll A)) B).mpr hab
      change s(a,b) ∈ (p.map e.toHom).edges
      rw [p.edges_map]
      exact List.mem_map.mpr ⟨s(A,B),Walk.adj_toSubgraph_iff_mem_edges.mp he,by simp [A,B,e]⟩
  · rintro ⟨x,p,hp,hC,hind⟩
    have hmem (y : V) : y ∈ p.support ↔ y ∈ C := hC ▸ List.mem_toFinset.symm
    refine ⟨⟨x,(hmem x).mp p.start_mem_support⟩,?_ ,?_⟩
    · apply (cutConnected_iff_preconnected_induced C).mpr
      have heq : (C : Set V) = {v | v ∈ p.support} := Set.ext fun y => (hmem y).symm
      rw [heq]
      exact p.connected_induce_support.preconnected
    · intro v hv
      obtain ⟨a,b,hab,habN⟩ := Set.ncard_eq_two.mp
        (hp.ncard_neighborSet_toSubgraph_eq_two ((hmem v).mpr hv))
      have ha : p.toSubgraph.Adj v a := by
        change a ∈ p.toSubgraph.neighborSet v
        rw [habN]
        simp
      have hb : p.toSubgraph.Adj v b := by
        change b ∈ p.toSubgraph.neighborSet v
        rw [habN]
        simp
      refine ⟨a,(hmem a).mp (p.mem_support_of_adj_toSubgraph ha.symm),
        b,(hmem b).mp (p.mem_support_of_adj_toSubgraph hb.symm),hab,ha.adj_sub,hb.adj_sub,?_⟩
      intro y hy hvy
      have hy' : y ∈ p.toSubgraph.neighborSet v :=
        Walk.adj_toSubgraph_iff_mem_edges.mpr (hind _ hv _ hy hvy)
      simpa [habN] using hy'

end MetricMSO.SPSyntax

end


section

open scoped Sym2

namespace FPTMetric16Isometric

open SimpleGraph MetricMSO

private theorem edge_mem_length_one {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (h : p.length = 1) : s(u,v) ∈ p.edges := by
  cases p with
  | nil => simp at h
  | cons e p =>
    cases p with
    | nil => simp
    | cons e' p => simp at h

/-- A shortest walk is chordless, including against edges of the ambient graph. -/
theorem shortest_no_chord {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b)
    (x : V) (hx : x ∈ p.support) (y : V) (hy : y ∈ p.support) (hxy : G.Adj x y) :
    s(x,y) ∈ p.edges := by
  classical
  induction p with
  | nil =>
    simp at hx hy
    subst x
    subst y
    exact (G.irrefl hxy).elim
  | @cons a c b e p ih =>
    have first (z : V) (hz : z ∈ (p.cons e).support) (hez : G.Adj a z) :
        s(a,z) ∈ (p.cons e).edges := by
      have hpre := length_eq_dist_of_subwalk hp ((p.cons e).isSubwalk_takeUntil hz)
      rw [dist_eq_one_iff_adj.mpr hez] at hpre
      exact (p.cons e).edges_takeUntil_subset_edges hz (edge_mem_length_one _ hpre)
    have hx0 := hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact first _ hy hxy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [Sym2.eq_swap]
      exact first _ hx0 hxy.symm
    have sub : p.IsSubwalk (p.cons e) := ⟨e.toWalk, .nil, by simp⟩
    have hp' := length_eq_dist_of_subwalk hp sub
    exact List.mem_cons_of_mem _ (ih hp' hxt hy)

/-- Shortest-path vertex sets inside C are exactly vertex sets of ambient-shortest arcs in C. -/
theorem shortest_subset_iff {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C P : Finset V) (a b : V) :
    (P ⊆ C ∧ IsShortestPathSet G P a b) ↔
      ∃ p : G.Walk a b, IsArc C p ∧ p.support.toFinset = P ∧ p.length = G.dist a b := by
  classical
  constructor
  · rintro ⟨hsub, ⟨rfl, rfl⟩ | ⟨_, p, hp, hsup, _, hlen⟩⟩
    · refine ⟨.nil, ⟨Walk.IsPath.nil, ?_⟩, by simp, by simp⟩
      intro x hx
      exact hsub (by simpa using hx)
    · exact ⟨p, ⟨hp, fun x hx => hsub (hsup ▸ List.mem_toFinset.mpr hx)⟩, hsup, hlen⟩
  · rintro ⟨p, hp, rfl, hlen⟩
    refine ⟨fun x hx => hp.2 x (List.mem_toFinset.mp hx), ?_⟩
    by_cases hab : a = b
    · subst b
      have hnil : p.Nil := Walk.length_eq_zero_iff.mp (by simpa using hlen)
      cases hnil
      exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨hab, p, hp.1, rfl,
        fun x hx y hy => shortest_no_chord p hlen x (List.mem_toFinset.mp hx)
          y (List.mem_toFinset.mp hy), hlen⟩

theorem induced_dist_eq_iff_shortest_subset {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (a b : V) (ha : a ∈ C) (hb : b ∈ C)
    (hreach : (G.induce (C : Set V)).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
    (G.induce (C : Set V)).dist ⟨a,ha⟩ ⟨b,hb⟩ = G.dist a b ↔
      ∃ P : Finset V, P ⊆ C ∧ IsShortestPathSet G P a b := by
  classical
  let H := G.induce (C : Set V)
  let emb := (Embedding.induce (C : Set V) (G := G)).toHom
  have hlower : G.dist a b ≤ H.dist ⟨a,ha⟩ ⟨b,hb⟩ := by
    obtain ⟨q,hq⟩ := hreach.exists_walk_length_eq_dist
    have hl := dist_le (q.map emb)
    change G.dist a b ≤ (q.map emb).length at hl
    simpa only [Walk.length_map, hq] using hl
  constructor
  · intro h
    obtain ⟨q,hlen⟩ := hreach.exists_walk_length_eq_dist
    let p := q.map emb
    have hplen : p.length = G.dist a b := by simpa [p, hlen] using h
    have hsub (x : V) (hx : x ∈ p.support) : x ∈ C := by
      rw [Walk.support_map] at hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact u.property
    exact ⟨p.support.toFinset, (shortest_subset_iff G C _ a b).mpr
      ⟨p, ⟨p.isPath_of_length_eq_dist hplen, hsub⟩, rfl, hplen⟩⟩
  · rintro ⟨P,hP⟩
    obtain ⟨p,hp,_,hlen⟩ := (shortest_subset_iff G C P a b).mp hP
    let q : H.Walk ⟨a,ha⟩ ⟨b,hb⟩ := p.induce (C : Set V) hp.2
    have hqu : q.length = p.length := by
      rw [← Walk.length_map emb q]
      exact congrArg Walk.length (p.map_induce hp.2)
    exact (dist_le q |>.trans_eq (hqu.trans hlen)).antisymm hlower

theorem geodesicCycleSet_iff_shortest_arcs {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) :
    IsGeodesicCycleSet G C ↔ IsCycleSet G C ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∃ P : Finset V, P ⊆ C ∧ IsShortestPathSet G P a b := by
  classical
  have connOf (hc : IsCycleSet G C) : (G.induce (C : Set V)).Connected := by
    obtain ⟨v,p,_,rfl,_⟩ := hc
    have he : (↑p.support.toFinset : Set V) = {v | v ∈ p.support} := by ext; simp
    rw [he]
    exact p.connected_induce_support
  constructor
  · rintro ⟨hc,hiso⟩
    exact ⟨hc, fun a ha b hb _ => (induced_dist_eq_iff_shortest_subset G C a b ha hb
      ((connOf hc).preconnected _ _)).mp (hiso a ha b hb)⟩
  · rintro ⟨hc,hs⟩
    refine ⟨hc, fun a ha b hb => ?_⟩
    by_cases hab : a = b
    · subst b
      simp
    · exact (induced_dist_eq_iff_shortest_subset G C a b ha hb
        ((connOf hc).preconnected _ _)).mpr (hs a ha b hb hab)


end FPTMetric16Isometric

end


section

set_option autoImplicit false
namespace MetricMSO.SPSyntax
open SPSemantics

private abbrev H {I : Instance} (ρ : Env I.n) (B : Builder) : Prop :=
  Sat I ρ (B (ρ.v.length, ρ.s.length))

private theorem aand {I : Instance} (ρ : Env I.n) (a b : Builder) :
    H ρ (Builder.and a b) ↔ H ρ a ∧ H ρ b := Iff.rfl

private theorem nnot {I : Instance} (ρ : Env I.n) (a : Builder) :
    H ρ (Builder.neg a) ↔ ¬ H ρ a := Iff.rfl

private theorem vexists {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    H ρ (Builder.exV k) ↔
      ∃ x : Fin I.n, H {ρ with v := ρ.v ++ [x]} (k ρ.v.length) := by
  simp only [H, Builder.exV, Sat, List.length_append, List.length_cons, List.length_nil]

private theorem sexists {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    H ρ (Builder.exVS k) ↔
      ∃ X : Finset (Fin I.n), H {ρ with s := ρ.s ++ [X]} (k ρ.s.length) := by
  simp only [H, Builder.exVS, Sat, List.length_append, List.length_cons, List.length_nil]

private theorem vall {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    H ρ (Builder.allV k) ↔
      ∀ x : Fin I.n, H {ρ with v := ρ.v ++ [x]} (k ρ.v.length) := by
  classical
  simp only [Builder.allV, nnot, vexists, not_exists, not_not]

private theorem iimp {I : Instance} (ρ : Env I.n) (a b : Builder) :
    H ρ (Builder.imp a b) ↔ (H ρ a → H ρ b) := by
  classical
  change (¬ (H ρ a ∧ ¬ H ρ b)) ↔ _
  tauto

private theorem keepVal {A : Type} {l : List A} {i : ℕ} {a : A}
    (h : l[i]? = some a) (b : A) : (l ++ [b])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

theorem sat_cycle_scoped {I : Instance} (ρ : Env I.n) (C : ℕ)
    (S : Finset (Fin I.n)) (hS : ρ.s[C]? = some S) :
    H ρ (Builder.cycle C) ↔ IsCycleSet I.G S := by
  classical
  rw [← cut_degree_iff_cycleSet]
  have hne : H ρ (Builder.exV fun a => Builder.memV a C) ↔ S.Nonempty := by
    rw [vexists]
    apply exists_congr
    intro a
    exact sat_memV {ρ with v := ρ.v ++ [a]} ρ.v.length C a S (by simp) hS _
  have hdeg : H ρ (Builder.allV fun a => Builder.imp (Builder.memV a C) (Builder.deg2 a C)) ↔
      ∀ a ∈ S, ExactlyTwoIn I.G S a := by
    rw [vall]
    apply forall_congr'
    intro a
    let ρa : Env I.n := {ρ with v := ρ.v ++ [a]}
    have ha : ρa.v[ρ.v.length]? = some a := by simp [ρa]
    change H ρa (Builder.imp _ _) ↔ _
    rw [iimp]
    change (Sat I ρa (Builder.memV _ _ _) → Sat I ρa (Builder.deg2 _ _ _)) ↔ _
    rw [sat_memV ρa _ C a S ha hS _, sat_deg2 ρa _ C a S ha hS]
    unfold ExactlyTwoIn
    constructor
    · intro h ha'
      obtain ⟨y,z,hyz,hy,hz,hay,haz,hall⟩ := h ha'
      exact ⟨y,hy,z,hz,hyz,hay,haz,hall⟩
    · intro h ha'
      obtain ⟨y,hy,z,hz,hyz,hay,haz,hall⟩ := h ha'
      exact ⟨y,z,hyz,hy,hz,hay,haz,hall⟩
  rw [Builder.cycle, aand, aand, hne, hdeg]
  have hh : H ρ (Builder.conn C) ↔ CutConnected I.G S := sat_conn ρ C S hS
  rw [hh]

/-- The shortest-path certificate already includes the identical Path conjunct. -/
theorem sat_arc_and_certSP_scoped {I : Instance} (M : ℕ) (hM : 3 ≤ M)
    (hG : cbl I.G < M) (ρ : Env I.n) (C P a b : ℕ)
    (S T : Finset (Fin I.n)) (x y : Fin I.n) (hS : ρ.s[C]? = some S)
    (hT : ρ.s[P]? = some T) (hx : ρ.v[a]? = some x) (hy : ρ.v[b]? = some y) :
    H ρ (Builder.and (Builder.arc C P a b) (Builder.certSP M P a b)) ↔
      T ⊆ S ∧ IsShortestPathSet I.G T x y := by
  have hs : H ρ (Builder.certSP M P a b) ↔ IsShortestPathSet I.G T x y :=
    sat_certSP_scoped M hM I hG ρ P a b T x y hT hx hy
  have hc (h : H ρ (Builder.certSP M P a b)) : H ρ (Builder.path P a b) :=
    ((aand ρ _ _).mp (show H ρ (Builder.and _ _) from h)).1
  have hsub : H ρ (Builder.subset P C) ↔ T ⊆ S := sat_subset ρ P C T S hT hS
  rw [aand, Builder.arc, aand, hsub]
  exact ⟨fun h => ⟨h.1.2, hs.mp h.2⟩, fun h => let k := hs.mpr h.2; ⟨⟨hc k,h.1⟩,k⟩⟩

theorem sat_isometric_scoped {I : Instance} (M : ℕ) (hM : 3 ≤ M) (hG : cbl I.G < M)
    (ρ : Env I.n) (C : ℕ) (S : Finset (Fin I.n))
    (hS : ρ.s[C]? = some S) :
    H ρ (Builder.isometric M C) ↔ IsGeodesicCycleSet I.G S := by
  classical
  rw [FPTMetric16Isometric.geodesicCycleSet_iff_shortest_arcs,
    Builder.isometric, aand, sat_cycle_scoped ρ C S hS]
  apply and_congr_right'
  let Q (a b : Fin I.n) : Prop := ∃ P : Finset (Fin I.n), P ⊆ S ∧ IsShortestPathSet I.G P a b
  have hr : (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q a b) ↔
      (∀ a b, a ∈ S → b ∈ S → a ≠ b → Q a b) :=
    ⟨fun h a b ha => h a ha b, fun h a ha b => h a b ha⟩
  change _ ↔ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q a b)
  rw [hr, vall]
  apply forall_congr'
  intro x
  rw [vall]
  apply forall_congr'
  intro y
  let ρxy : Env I.n := {ρ with v := ρ.v ++ [x] ++ [y]}
  have hx : ρxy.v[ρ.v.length]? = some x := keepVal (by simp) y
  have hy : ρxy.v[(ρ.v ++ [x]).length]? = some y := by simp [ρxy]
  change H ρxy (Builder.imp _ _) ↔ _
  have mx : H ρxy (Builder.memV ρ.v.length C) ↔ x ∈ S :=
    sat_memV ρxy _ _ x S hx hS _
  have my : H ρxy (Builder.memV (ρ.v ++ [x]).length C) ↔ y ∈ S :=
    sat_memV ρxy _ _ y S hy hS _
  have exy : H ρxy (Builder.eqV ρ.v.length (ρ.v ++ [x]).length) ↔ x = y :=
    sat_eqV ρxy _ _ x y hx hy _
  rw [iimp, aand, aand, nnot, mx, my, exy]
  simp only [and_imp]
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [sexists]
  unfold Q
  apply exists_congr
  intro T
  let ρT : Env I.n := {ρxy with s := ρxy.s ++ [T]}
  change H ρT _ ↔ _
  exact sat_arc_and_certSP_scoped M hM hG ρT C ρxy.s.length _ _ S T x y
    (keepVal hS T) (by simp [ρT]) hx hy


end MetricMSO.SPSyntax

end


section

set_option autoImplicit false

namespace MetricMSO.SPSyntax
open SimpleGraph

/-- The set-cut test in the published `Builder.forw`, after interpreting all binders. -/
def ForwardCut {V : Type} (G : SimpleGraph V) (P : Finset V) (a b r z : V) : Prop :=
  r ∈ P ∧ z ∈ P ∧ G.Adj r z ∧
    ∃ Z : Finset V, Z ⊆ P ∧ a ∈ Z ∧ r ∈ Z ∧ b ∉ Z ∧ z ∉ Z ∧
      ∀ x y, x ∈ Z → y ∈ P → y ∉ Z → G.Adj x y → x = r ∧ y = z

/-- The published forward-cut predicate picks out exactly the oriented darts of
an induced path. This also handles the singleton path without a nondegeneracy hypothesis. -/
theorem forwardCut_iff_mem_darts {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {P : Finset V} {a b r z : V}
    (p : G.Walk a b) (hp : p.IsPath) (hP : p.support.toFinset = P)
    (hind : ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → s(x,y) ∈ p.edges) :
    ForwardCut G P a b r z ↔ ∃ e ∈ p.darts, e.fst = r ∧ e.snd = z := by
  have hs (i : ℕ) : p.getVert i ∈ P :=
    hP ▸ List.mem_toFinset.mpr (p.getVert_mem_support i)
  constructor
  · rintro ⟨_, _, _, Z, _, ha, _, hb, _, hZ⟩
    have hex : ∃ i ≤ p.length, p.getVert i ∉ Z :=
      ⟨p.length, le_rfl, by simpa using hb⟩
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    have hjpos : 0 < j := by
      by_contra h
      have h0 : j = 0 := by omega
      have hh : Nat.find hex = 0 := h0
      exact hj.2 (by simpa [hh] using ha)
    let i := j - 1
    have hi' : i + 1 = j := by dsimp [i]; omega
    have hi : i < p.length := by have := hj.1; omega
    have hiZ : p.getVert i ∈ Z := by
      by_contra h
      exact (Nat.find_min hex (show i < j by omega)) ⟨hi.le,h⟩
    have hrz := hZ _ _ hiZ (hs (i+1)) (by simpa [hi'] using hj.2) (p.adj_getVert_succ hi)
    have hdi : i < p.darts.length := by rwa [p.length_darts]
    exact ⟨p.darts[i], List.getElem_mem hdi, by simpa [p.darts_getElem_eq_getVert] using hrz⟩
  · rintro ⟨e, he, hr, hz⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hi' : i < p.length := by rwa [p.length_darts] at hi
    rw [p.darts_getElem_eq_getVert] at hr hz
    subst r
    subst z
    classical
    let Z := P.filter (fun v => ∃ j ≤ i, p.getVert j = v)
    have memZ (j : ℕ) (hj : j ≤ i) : p.getVert j ∈ Z :=
      Finset.mem_filter.mpr ⟨hs _, j, hj, rfl⟩
    have notZ (j : ℕ) (hij : i < j) (hj : j ≤ p.length) : p.getVert j ∉ Z := by
      intro h
      obtain ⟨_, k, hk, he⟩ := Finset.mem_filter.mp h
      have := hp.getVert_injOn (show k ≤ p.length by omega) hj he
      omega
    refine ⟨hs _, hs _, p.adj_getVert_succ hi', Z, Finset.filter_subset _ _,
      ?_, memZ i le_rfl, ?_, notZ (i+1) (by omega) (by omega), ?_⟩
    · simpa using memZ 0 (Nat.zero_le i)
    · simpa using notZ p.length hi' le_rfl
    · intro x y hx hy hyZ hxy
      obtain ⟨hxP, j, hj, rfl⟩ := Finset.mem_filter.mp hx
      rcases path_edge_has_neighbor_index p hp (show j ≤ p.length by omega)
          (hind _ hxP _ hy hxy) with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact (hyZ (memZ _ (by omega))).elim
      · have hji : j = i := by by_contra h; exact hyZ (memZ _ (by omega))
        subst j
        exact ⟨rfl,rfl⟩

end MetricMSO.SPSyntax

end


section

set_option autoImplicit false

namespace MetricMSO.SPSyntax
open SimpleGraph

/-- No simple path traverses an edge in both directions. -/
theorem opposite_not_mem_darts_map_of_path {V : Type} {G : SimpleGraph V} {a b r z : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (h : (r,z) ∈ p.darts.map (·.toProd)) : (z,r) ∉ p.darts.map (·.toProd) := by
  intro h'
  obtain ⟨d,hd,hd'⟩ := List.mem_map.mp h
  obtain ⟨e,he,he'⟩ := List.mem_map.mp h'
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
  have hi' : i < p.length := by rwa [p.length_darts] at hi
  have hj' : j < p.length := by rwa [p.length_darts] at hj
  rw [p.darts_getElem_eq_getVert] at hd' he'
  have hij : i = j+1 := hp.getVert_injOn (show _ ≤ p.length by omega) (show _ ≤ p.length by omega)
    ((congrArg Prod.fst hd').trans (congrArg Prod.snd he').symm)
  have hji : j = i+1 := hp.getVert_injOn (show _ ≤ p.length by omega) (show _ ≤ p.length by omega)
    ((congrArg Prod.fst he').trans (congrArg Prod.snd hd').symm)
  omega

/-- For induced paths, signs in the published numeric `arcEps` agree with the
two cut predicates used in the published MSO formula. -/
theorem forwardCut_arcEps_signs {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {P : Finset V} {a b r z : V}
    (p : G.Walk a b) (hp : p.IsPath) (hP : p.support.toFinset = P)
    (hind : ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → s(x,y) ∈ p.edges) :
    (arcEps p r z = 1 ↔ ForwardCut G P a b r z) ∧
    (arcEps p r z = -1 ↔ ForwardCut G P a b z r) ∧
    (arcEps p r z = 0 ↔ ¬ ForwardCut G P a b r z ∧ ¬ ForwardCut G P a b z r) := by
  classical
  have hc (x y : V) : ForwardCut G P a b x y ↔ (x,y) ∈ p.darts.map (·.toProd) := by
    rw [forwardCut_iff_mem_darts p hp hP hind, List.mem_map]
    exact ⟨fun ⟨e,he,hx,hy⟩ => ⟨e,he,Prod.ext hx hy⟩, fun ⟨e,he,h⟩ =>
      ⟨e,he,congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  rw [hc, hc]
  by_cases h : (r,z) ∈ p.darts.map (·.toProd)
  · simp [arcEps, h, opposite_not_mem_darts_map_of_path p hp h]
  · by_cases h' : (z,r) ∈ p.darts.map (·.toProd) <;> simp [arcEps, h, h']

end MetricMSO.SPSyntax

end


section

set_option autoImplicit false
namespace MetricMSO.SPSemantics

private abbrev H {I : Instance} (ρ : Env I.n) (B : Builder) : Prop :=
  Sat I ρ (B (ρ.v.length, ρ.s.length))

private theorem h_and {I : Instance} (ρ : Env I.n) (a b : Builder) :
    H ρ (Builder.and a b) ↔ H ρ a ∧ H ρ b := Iff.rfl

private theorem h_neg {I : Instance} (ρ : Env I.n) (a : Builder) :
    H ρ (Builder.neg a) ↔ ¬ H ρ a := Iff.rfl

private theorem h_exVS {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    H ρ (Builder.exVS k) ↔
      ∃ S : Finset (Fin I.n), H {ρ with s := ρ.s ++ [S]} (k ρ.s.length) := by
  simp only [H, Builder.exVS, Sat, List.length_append, List.length_cons, List.length_nil]

private theorem h_exV {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    H ρ (Builder.exV k) ↔
      ∃ x : Fin I.n, H {ρ with v := ρ.v ++ [x]} (k ρ.v.length) := by
  simp only [H, Builder.exV, Sat, List.length_append, List.length_cons, List.length_nil]

private theorem h_allV {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    H ρ (Builder.allV k) ↔
      ∀ x : Fin I.n, H {ρ with v := ρ.v ++ [x]} (k ρ.v.length) := by
  classical
  simp only [Builder.allV, h_neg, h_exV, not_exists, not_not]

private theorem h_imp {I : Instance} (ρ : Env I.n) (a b : Builder) :
    H ρ (Builder.imp a b) ↔ (H ρ a → H ρ b) := by
  classical
  change (¬ (H ρ a ∧ ¬ H ρ b)) ↔ _
  tauto

private theorem keep {A : Type} {l : List A} {i : ℕ} {a : A}
    (h : l[i]? = some a) (b : A) : (l ++ [b])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

private theorem h_mem {I : Instance} (ρ : Env I.n) (x X : ℕ)
    (a : Fin I.n) (S : Finset (Fin I.n))
    (ha : ρ.v[x]? = some a) (hS : ρ.s[X]? = some S) :
    H ρ (Builder.memV x X) ↔ a ∈ S := sat_memV ρ x X a S ha hS _

private theorem h_adj {I : Instance} (ρ : Env I.n) (x y : ℕ)
    (a b : Fin I.n) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b) :
    H ρ (Builder.adj x y) ↔ I.G.Adj a b := sat_adj ρ x y a b ha hb _

private theorem h_eq {I : Instance} (ρ : Env I.n) (x y : ℕ)
    (a b : Fin I.n) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b) :
    H ρ (Builder.eqV x y) ↔ a = b := sat_eqV ρ x y a b ha hb _

private theorem h_subset {I : Instance} (ρ : Env I.n) (Y P : ℕ)
    (S T : Finset (Fin I.n)) (hS : ρ.s[Y]? = some S) (hT : ρ.s[P]? = some T) :
    H ρ (Builder.subset Y P) ↔ S ⊆ T := sat_subset ρ Y P S T hS hT

/-- Read the exact builder in any environment in which its named variables
have the given values. Only fresh local levels are introduced. -/
theorem sat_forw_iff_forwardCut {I : Instance} (ρ : Env I.n) (P a b r z : ℕ)
    (S : Finset (Fin I.n)) (aa bb rr zz : Fin I.n)
    (hS : ρ.s[P]? = some S) (ha : ρ.v[a]? = some aa) (hb : ρ.v[b]? = some bb)
    (hr : ρ.v[r]? = some rr) (hz : ρ.v[z]? = some zz) :
    H ρ (Builder.forw P a b r z) ↔ SPSyntax.ForwardCut I.G S aa bb rr zz := by
  classical
  rw [Builder.forw, SPSyntax.ForwardCut]
  simp only [h_and]
  rw [h_mem ρ r P rr S hr hS, h_mem ρ z P zz S hz hS, h_adj ρ r z rr zz hr hz]
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  rw [h_exVS]
  apply exists_congr
  intro Z
  let ρZ : Env I.n := {ρ with s := ρ.s ++ [Z]}
  change H ρZ _ ↔ _
  have hZ : ρZ.s[ρ.s.length]? = some Z := by simp [ρZ]
  have hSZ : ρZ.s[P]? = some S := keep hS Z
  simp only [h_and, h_neg]
  rw [h_subset ρZ _ P Z S hZ hSZ, h_mem ρZ a _ aa Z ha hZ,
    h_mem ρZ r _ rr Z hr hZ, h_mem ρZ b _ bb Z hb hZ,
    h_mem ρZ z _ zz Z hz hZ]
  iterate 5 apply and_congr_right'
  rw [h_allV]
  apply forall_congr'
  intro x
  rw [h_allV]
  apply forall_congr'
  intro y
  let ρxy : Env I.n := {ρZ with v := ρZ.v ++ [x] ++ [y]}
  have hx : ρxy.v[ρZ.v.length]? = some x := keep (by simp) y
  have hy : ρxy.v[(ρZ.v ++ [x]).length]? = some y := by simp [ρxy]
  have hxr : ρxy.v[r]? = some rr := keep (keep hr x) y
  have hxz : ρxy.v[z]? = some zz := keep (keep hz x) y
  change H ρxy (Builder.imp _ _) ↔ _
  rw [h_imp]
  simp only [h_and, h_neg]
  rw [h_mem ρxy _ _ x Z hx hZ, h_mem ρxy _ _ y S hy hSZ,
    h_mem ρxy _ _ y Z hy hZ, h_adj ρxy _ _ x y hx hy,
    h_eq ρxy _ r x rr hx hxr, h_eq ρxy _ z y zz hy hxz]
  tauto

end MetricMSO.SPSemantics

end


section

set_option autoImplicit false

namespace MetricMSO.Builder
private theorem top_exVS {I : Instance} (ρ : Env I.n) (k : ℕ → Builder) :
    Holds I ρ (exVS k) ↔
      ∃ A : Finset (Fin I.n), Holds I {ρ with s := ρ.s ++ [A]} (k ρ.s.length) := by
  simp only [Holds, exVS, Sat, List.length_append, List.length_cons, List.length_nil]

/-- Decode the outer guarded certificate, preserving the two fresh set levels. -/
theorem holds_certEqGC_iff_binders {I : Instance} (ρ : Env I.n)
    (M C x y u v : ℕ) (A : Finset (Fin I.n)) (xx yy uu vv : Fin I.n)
    (hA : ρ.s[C]? = some A)
    (hx : ρ.v[x]? = some xx) (hy : ρ.v[y]? = some yy)
    (hu : ρ.v[u]? = some uu) (hv : ρ.v[v]? = some vv) :
    Holds I ρ (certEqGC M C x y u v) ↔
    Holds I ρ (isometric M C) ∧ xx ∈ A ∧ yy ∈ A ∧ uu ∈ A ∧ vv ∈ A ∧
      ∃ P Q : Finset (Fin I.n),
        let σ : Env I.n := {ρ with s := ρ.s ++ [P,Q]}
        let p := ρ.s.length
        let q := p+1
        Holds I σ (arc C p x y) ∧ Holds I σ (certSP M p x y) ∧
        Holds I σ (arc C q u v) ∧ Holds I σ (certSP M q u v) ∧
        Holds I σ (eqLen (2*M+1) C p x y q u v) := by
  unfold certEqGC
  simp only [holds_and_colors, holds_mem_at_colors I ρ x C xx A hx hA,
    holds_mem_at_colors I ρ y C yy A hy hA, holds_mem_at_colors I ρ u C uu A hu hA,
    holds_mem_at_colors I ρ v C vv A hv hA, top_exVS]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]

/-- Any satisfying assignment puts all referenced old levels in scope. -/
theorem certEqGC_binds_old_parameters {I : Instance} (ρ : Env I.n)
    (M C x y u v : ℕ) (h : Holds I ρ (certEqGC M C x y u v)) :
    ∃ A xx yy uu vv, ρ.s[C]? = some A ∧ ρ.v[x]? = some xx ∧ ρ.v[y]? = some yy ∧
      ρ.v[u]? = some uu ∧ ρ.v[v]? = some vv := by
  unfold certEqGC at h
  simp only [holds_and_colors] at h
  obtain ⟨_,hx,hy,hu,hv,_⟩ := h
  change ∃ a S, ρ.v[x]? = some a ∧ ρ.s[C]? = some S ∧ a ∈ S at hx
  change ∃ a S, ρ.v[y]? = some a ∧ ρ.s[C]? = some S ∧ a ∈ S at hy
  change ∃ a S, ρ.v[u]? = some a ∧ ρ.s[C]? = some S ∧ a ∈ S at hu
  change ∃ a S, ρ.v[v]? = some a ∧ ρ.s[C]? = some S ∧ a ∈ S at hv
  obtain ⟨xx,A,hx,hA,_⟩ := hx
  obtain ⟨yy,_,hy,_,_⟩ := hy
  obtain ⟨uu,_,hu,_,_⟩ := hu
  obtain ⟨vv,_,hv,_,_⟩ := hv
  exact ⟨A,xx,yy,uu,vv,hA,hx,hy,hu,hv⟩

end MetricMSO.Builder

end


section

namespace MetricMSO.Builder

/-- A signed cyclic color shift as the canonical finite residue. -/
def shiftColor {N : ℕ} (i : Fin N) (j : ℤ) : Fin N :=
  ⟨(((i.val : ℤ) + j) % N).toNat, by
    have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact (Int.toNat_lt_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))).2
      (Int.emod_lt_of_pos _ hN)⟩

private theorem cast_shiftColor {N : ℕ} (i : Fin N) (j : ℤ) :
    ((shiftColor i j).val : ZMod N) = (i.val : ZMod N) + (j : ZMod N) := by
  rw [show ((shiftColor i j).val : ZMod N) =
     ((((i.val : ℤ) + j) % (N : ℤ)).toNat : ZMod N) by rfl]
  have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne'),
    ZMod.intCast_mod, Int.cast_add, Int.cast_natCast]

/-- Semantics of the exact Diff formula in any environment supplying all its
named free variables. -/
theorem holds_diff (I : Instance) (ρ : Env I.n) (N r z : ℕ) (X : ℕ → ℕ) (j : ℤ)
    (sets : Fin N → Finset (Fin I.n)) (hsets : ∀ i : Fin N, ρ.s[X i]? = some (sets i))
    (a b : Fin I.n) (ha : ρ.v[r]? = some a) (hb : ρ.v[z]? = some b) :
    Holds I ρ (diff N X r z j) ↔
      ∃ i : Fin N, a ∈ sets i ∧ b ∈ sets (shiftColor i j) := by
  unfold diff
  rw [holds_or_ofFn_colors]
  apply exists_congr
  intro i
  rw [holds_and_colors]
  exact and_congr (holds_mem_at_colors I ρ _ _ a _ ha (hsets i))
    (holds_mem_at_colors I ρ _ _ b _ hb (hsets (shiftColor i j)))

/-- The partition clauses determine a unique label per vertex, so Diff
is exactly a modular difference condition under a decoded partition. -/
theorem holds_diff_iff_sub (I : Instance) (ρ : Env I.n) (N r z : ℕ) (X : ℕ → ℕ) (j : ℤ)
    (sets : Fin N → Finset (Fin I.n)) (hsets : ∀ i : Fin N, ρ.s[X i]? = some (sets i))
    (lab : Fin I.n → Fin N) (hmem : ∀ a i, a ∈ sets i ↔ lab a = i)
    (a b : Fin I.n) (ha : ρ.v[r]? = some a) (hb : ρ.v[z]? = some b) :
    Holds I ρ (diff N X r z j) ↔
      ((lab b).val : ZMod N) - ((lab a).val : ZMod N) = (j : ZMod N) := by
  rw [holds_diff I ρ N r z X j sets hsets a b ha hb]
  simp only [hmem]
  constructor
  · rintro ⟨i, hi, hj⟩
    rw [hi, hj, cast_shiftColor]
    simp
  · intro h
    refine ⟨lab a,rfl,?_⟩
    apply Fin.ext
    have hv : ((lab b).val : ZMod N) = ((shiftColor (lab a) j).val : ZMod N) :=
      (sub_eq_iff_eq_add.mp h).trans (by rw [cast_shiftColor, add_comm])
    simpa only [ZMod.val_natCast_of_lt (lab b).isLt,
      ZMod.val_natCast_of_lt (shiftColor (lab a) j).isLt] using (congrArg ZMod.val hv)


private def deltas : List ℤ := [-2, -1, 0, 1, 2]

private theorem mem_deltas (j : ℤ) : j ∈ deltas ↔ |j| ≤ 2 := by
  simp only [deltas, List.mem_cons, List.not_mem_nil, or_false, abs_le]
  omega

private theorem holds_or_map {α : Type} (I : Instance) (ρ : Env I.n)
    (l : List α) (f : α → Builder) :
    Holds I ρ (bigOr (l.map f)) ↔ ∃ x ∈ l, Holds I ρ (f x) := by
  rw [holds_bigOr_colors]
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact ⟨x,hx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨f x,List.mem_map.mpr ⟨x,hx,rfl⟩,h⟩

private def windBody (η : Bool) (N C P s t Q u v : ℕ) (X : ℕ → ℕ) : Builder :=
  and (part N X) (allV fun r => allV fun z => imp (adj r z)
    (and (bigOr (deltas.map fun j => diff N X r z j))
      (imp (and (memV r C) (memV z C))
        (bigOr (deltas.map fun j =>
          and (beta η j P s t Q u v r z) (diff N X r z j))))))

private theorem wind_eq (η : Bool) (N C P s t Q u v : ℕ) :
    wind η N C P s t Q u v = exVSn N (windBody η N C P s t Q u v) := rfl

/-- The cycle-winding graph condition of Lemma 4.2. -/
def CyclicWind (I : Instance) (N : ℕ) (S : Finset (Fin I.n))
    (β : Fin I.n → Fin I.n → ℤ) (c : Fin I.n → ZMod N) : Prop :=
  (∀ a b, I.G.Adj a b → ∃ j : ℤ, |j| ≤ 2 ∧ c b - c a = (j : ZMod N)) ∧
  (∀ a ∈ S, ∀ b ∈ S, I.G.Adj a b → c b - c a = (β a b : ZMod N))

/-- Match the integer-bound presentation of the certificate to the exact
set-membership formulation of MetricMSO Lemma 4.2. -/
theorem cyclicWind_iff_mem (I : Instance) (N : ℕ) (S : Finset (Fin I.n))
    (β : Fin I.n → Fin I.n → ℤ) (c : Fin I.n → ZMod N) :
    CyclicWind I N S β c ↔
      (∀ a b, I.G.Adj a b → ∃ j : ℤ,
        j ∈ ({-2,-1,0,1,2} : Set ℤ) ∧ c b - c a = (j : ZMod N)) ∧
      (∀ a ∈ S, ∀ b ∈ S, I.G.Adj a b → c b - c a = (β a b : ZMod N)) := by
  have h (j : ℤ) : j ∈ ({-2,-1,0,1,2} : Set ℤ) ↔ |j| ≤ 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, abs_le]
    omega
  simp only [CyclicWind, h]

/-- Indexed Boolean case analysis used in Wind is exactly the two local
modular conditions, provided the Beta atom identifies the integer difference.
The formula's outer existential partition is handled separately. -/
private theorem holds_wind_constraints (I : Instance) (ρ : Env I.n) (η : Bool)
    (N C P s t Q u v : ℕ) (X : ℕ → ℕ) (S : Finset (Fin I.n))
    (hS : ρ.s[C]? = some S) (β : Fin I.n → Fin I.n → ℤ)
    (hsize : ∀ a ∈ S, ∀ b ∈ S, I.G.Adj a b → |β a b| ≤ 2)
    (hβ : ∀ (a b : Fin I.n) (j : ℤ), a ∈ S → b ∈ S → I.G.Adj a b →
      (Holds I {ρ with v := (ρ.v ++ [a]) ++ [b]} (beta η j P s t Q u v
        ρ.v.length (ρ.v ++ [a]).length) ↔ β a b = j))
    (sets : Fin N → Finset (Fin I.n)) (hsets : ∀ i : Fin N, ρ.s[X i]? = some (sets i))
    (lab : Fin I.n → Fin N) (hmem : ∀ a i, a ∈ sets i ↔ lab a = i) :
    Holds I ρ (allV fun r => allV fun z => imp (adj r z)
      (and (bigOr (deltas.map fun j => diff N X r z j))
        (imp (and (memV r C) (memV z C))
          (bigOr (deltas.map fun j => and (beta η j P s t Q u v r z) (diff N X r z j)))))) ↔
      CyclicWind I N S β (fun a => ((lab a).val : ZMod N)) := by
  rw [holds_allV_colors]
  have hh (a b : Fin I.n) :
      let ρ' := {ρ with v := (ρ.v ++ [a]) ++ [b]}
      let r := ρ.v.length
      let z := (ρ.v ++ [a]).length
      Holds I ρ' (imp (adj r z)
        (and (bigOr (deltas.map fun j => diff N X r z j))
          (imp (and (memV r C) (memV z C))
            (bigOr (deltas.map fun j => and (beta η j P s t Q u v r z) (diff N X r z j)))))) ↔
      (I.G.Adj a b →
        (∃ j : ℤ, |j| ≤ 2 ∧ ((lab b).val : ZMod N) - ((lab a).val : ZMod N) = (j : ZMod N)) ∧
        (a ∈ S ∧ b ∈ S → ((lab b).val : ZMod N) - ((lab a).val : ZMod N) = (β a b : ZMod N))) := by
    dsimp only
    let R := {ρ with v := (ρ.v ++ [a]) ++ [b]}
    let r := ρ.v.length
    let z := (ρ.v ++ [a]).length
    change Holds I R (imp (adj r z) _) ↔ _
    have ha : R.v[r]? = some a := get_append_first_colors _ _ _
    have hb : R.v[z]? = some b := get_here_colors _ _
    rw [holds_imp_colors, holds_adj_at_colors I R r z a b ha hb]
    apply imp_congr_right
    intro hadj
    rw [holds_and_colors, holds_imp_colors, holds_and_colors]
    rw [holds_mem_at_colors I R r C a S ha hS, holds_mem_at_colors I R z C b S hb hS]
    have hd (j : ℤ) := holds_diff_iff_sub I R N r z X j sets hsets lab hmem a b ha hb
    dsimp only [r, z] at hd
    simp only [holds_or_map, holds_and_colors, mem_deltas, hd]
    apply and_congr_right'
    apply imp_congr_right
    rintro ⟨has,hbs⟩
    constructor
    · rintro ⟨j,_,hj,he⟩
      have hj' := (hβ a b j has hbs hadj).mp hj
      rwa [hj']
    · intro he
      exact ⟨β a b,hsize a has b hbs hadj,(hβ a b _ has hbs hadj).mpr rfl,he⟩
  change (∀ a, Holds I {ρ with v := ρ.v ++ [a]} _) ↔ _
  simp only [holds_allV_colors, hh, CyclicWind]
  constructor
  · intro h
    exact ⟨fun a b hadj => (h a b hadj).1, fun a ha b hb hadj => (h a b hadj).2 ⟨ha,hb⟩⟩
  · rintro ⟨h,h'⟩ a b hadj
    exact ⟨h a b hadj, fun ⟨ha,hb⟩ => h' a ha b hb hadj⟩


/-- Complete semantic decoding of the published Wind formula, conditional only
on the local Beta formulas agreeing with their graph interpretation. -/
theorem holds_wind_of_beta (I : Instance) (ρ : Env I.n) (η : Bool)
    (N C P s t Q u v : ℕ) (hN : 0 < N) (S : Finset (Fin I.n))
    (hS : ρ.s[C]? = some S) (β : Fin I.n → Fin I.n → ℤ)
    (hsize : ∀ a ∈ S, ∀ b ∈ S, I.G.Adj a b → |β a b| ≤ 2)
    (hβ : ∀ (L : List (Finset (Fin I.n))), L.length = N →
      ∀ (a b : Fin I.n) (j : ℤ), a ∈ S → b ∈ S → I.G.Adj a b →
      (Holds I {ρ with s := ρ.s ++ L, v := (ρ.v ++ [a]) ++ [b]}
        (beta η j P s t Q u v ρ.v.length (ρ.v ++ [a]).length) ↔ β a b = j)) :
    Holds I ρ (wind η N C P s t Q u v) ↔
      ∃ c : Fin I.n → ZMod N, CyclicWind I N S β c := by
  classical
  rw [wind_eq, holds_exVSn]
  let X : ℕ → ℕ := fun i => if i < N then ρ.s.length + i else 0
  have hget (L : List (Finset (Fin I.n))) (sets : Fin N → Finset (Fin I.n))
      (e : ∀ i : Fin N, L[i.val]? = some (sets i)) (i : Fin N) :
      (ρ.s ++ L)[X i.val]? = some (sets i) := by
    rw [show X i.val = ρ.s.length + i.val by simp [X, i.isLt],
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact e i
  constructor
  · rintro ⟨L,hL,hbody⟩
    let R := {ρ with s := ρ.s ++ L}
    let sets (i : Fin N) := L[i.val]'(by rw [hL]; exact i.isLt)
    have hsets (i : Fin N) : R.s[X i]? = some (sets i) :=
      hget L sets (fun i => List.getElem?_eq_some_iff.mpr ⟨by rw [hL]; exact i.isLt,rfl⟩) i
    have hS' : R.s[C]? = some S := get_append_old_colors _ _ _ _ hS
    change Holds I R (windBody η N C P s t Q u v X) at hbody
    unfold windBody at hbody
    rw [holds_and_colors, holds_part I R N X sets hsets] at hbody
    obtain ⟨hpart,hedge⟩ := hbody
    let lab (a : Fin I.n) : Fin N := (hpart a).1.choose
    have hmem (a : Fin I.n) (i : Fin N) : a ∈ sets i ↔ lab a = i := by
      have h := (hpart a).1.choose_spec
      constructor
      · intro hi
        rcases lt_trichotomy (lab a) i with hlt | he | hgt
        · exact ((hpart a).2 _ _ hlt ⟨h,hi⟩).elim
        · exact he
        · exact ((hpart a).2 _ _ hgt ⟨hi,h⟩).elim
      · rintro rfl
        exact h
    exact ⟨_, (holds_wind_constraints I R η N C P s t Q u v X S hS' β hsize
      (hβ L hL) sets hsets lab hmem).mp hedge⟩
  · rintro ⟨c,hc⟩
    let : NeZero N := ⟨Nat.ne_of_gt hN⟩
    let lab (a : Fin I.n) : Fin N := ⟨(c a).val, (c a).val_lt⟩
    let sets (i : Fin N) : Finset (Fin I.n) := Finset.univ.filter (fun a => lab a = i)
    let L : List (Finset (Fin I.n)) := List.ofFn sets
    have hL : L.length = N := by simp [L]
    let R := {ρ with s := ρ.s ++ L}
    have hsets (i : Fin N) : R.s[X i]? = some (sets i) :=
      hget L sets (fun i => by simp [L, i.isLt]) i
    have hS' : R.s[C]? = some S := get_append_old_colors _ _ _ _ hS
    have hmem (a : Fin I.n) (i : Fin N) : a ∈ sets i ↔ lab a = i := by simp [sets]
    refine ⟨L,hL,?_⟩
    change Holds I R (windBody η N C P s t Q u v X)
    unfold windBody
    rw [holds_and_colors, holds_part I R N X sets hsets]
    constructor
    · intro a
      refine ⟨⟨lab a,(hmem a _).mpr rfl⟩,?_⟩
      intro i j hij ⟨hi,hj⟩
      exact (ne_of_lt hij) (((hmem a i).mp hi).symm.trans ((hmem a j).mp hj))
    · apply (holds_wind_constraints I R η N C P s t Q u v X S hS' β hsize
        (hβ L hL) sets hsets lab hmem).mpr
      have hcast : (fun a => ((lab a).val : ZMod N)) = c := by
        funext a
        exact ZMod.natCast_zmod_val (c a)
      rwa [hcast]


/-- Complete reduction of the literal EqLen formula to the finite-winding
certificate for one of the two signs. -/
theorem holds_eqLen_of_beta (I : Instance) (ρ : Env I.n)
    (N C P s t Q u v : ℕ) (hN : 0 < N) (S : Finset (Fin I.n))
    (hS : ρ.s[C]? = some S) (β : Bool → Fin I.n → Fin I.n → ℤ)
    (hsize : ∀ η a, a ∈ S → ∀ b, b ∈ S → I.G.Adj a b → |β η a b| ≤ 2)
    (hβ : ∀ η (L : List (Finset (Fin I.n))), L.length = N →
      ∀ (a b : Fin I.n) (j : ℤ), a ∈ S → b ∈ S → I.G.Adj a b →
      (Holds I {ρ with s := ρ.s ++ L, v := (ρ.v ++ [a]) ++ [b]}
        (beta η j P s t Q u v ρ.v.length (ρ.v ++ [a]).length) ↔ β η a b = j)) :
    Holds I ρ (eqLen N C P s t Q u v) ↔
      ∃ (η : Bool) (c : Fin I.n → ZMod N), CyclicWind I N S (β η) c := by
  unfold eqLen
  rw [holds_or_colors, holds_wind_of_beta I ρ true N C P s t Q u v hN S hS
    (β true) (hsize true) (hβ true),
    holds_wind_of_beta I ρ false N C P s t Q u v hN S hS
    (β false) (hsize false) (hβ false)]
  constructor
  · intro h
    rcases h with ⟨c,h⟩ | ⟨c,h⟩
    · exact ⟨true,c,h⟩
    · exact ⟨false,c,h⟩
  · rintro ⟨η,c,hc⟩
    cases η
    · exact Or.inr ⟨c,hc⟩
    · exact Or.inl ⟨c,hc⟩


/-- Local sign tests reduce to the integer arc derivative once the directional
cut formula has been decoded in both directions. -/
theorem holds_eps_of_forw (I : Instance) (ρ : Env I.n)
    (P s t r z : ℕ) (e : ℤ)
    (hp : Holds I ρ (forw P s t r z) ↔ e = 1)
    (hm : Holds I ρ (forw P s t z r) ↔ e = -1)
    (h0 : (¬ Holds I ρ (forw P s t r z) ∧ ¬ Holds I ρ (forw P s t z r)) ↔ e = 0)
    (j : ℤ) (hj : |j| ≤ 1) :
    Holds I ρ (eps P s t r z j) ↔ e = j := by
  have h := abs_le.mp hj
  have casesJ : j = 1 ∨ j = -1 ∨ j = 0 := by omega
  rcases casesJ with rfl | rfl | rfl
  · simpa [eps] using hp
  · simpa [eps] using hm
  · simpa [eps, holds_and_colors, show ∀ b : Builder, Holds I ρ (neg b) ↔ ¬ Holds I ρ b from
      fun _ => Iff.rfl] using h0

private theorem mem_small (j : ℤ) : j ∈ ([-1,0,1] : List ℤ) ↔ |j| ≤ 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, abs_le]
  omega

/-- Exact interpretation of the finite Beta disjunction, conditional on
interpreting the two finite arc sign tests. -/
theorem holds_beta_of_eps (I : Instance) (ρ : Env I.n)
    (η : Bool) (P s t Q u v r z : ℕ) (e f j : ℤ)
    (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (hp : ∀ h, |h| ≤ 1 → (Holds I ρ (eps P s t r z h) ↔ e = h))
    (hq : ∀ k, |k| ≤ 1 → (Holds I ρ (eps Q u v r z k) ↔ f = k)) :
    Holds I ρ (beta η j P s t Q u v r z) ↔ (if η then e - f else e + f) = j := by
  unfold beta
  rw [holds_bigOr_colors]
  constructor
  · rintro ⟨b,hb,hs⟩
    obtain ⟨h,hh,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,hk,hb⟩ := List.mem_filterMap.mp hb
    by_cases hbtest : (if η then h - k else h + k) = j
    · simp only [if_pos hbtest, Option.some.injEq] at hb
      rw [← hb, holds_and_colors] at hs
      have heh := (hp h ((mem_small h).mp hh)).mp hs.1
      have hfk := (hq k ((mem_small k).mp hk)).mp hs.2
      rwa [heh,hfk]
    · simp [hbtest] at hb
  · intro hβ
    let b := and (eps P s t r z e) (eps Q u v r z f)
    refine ⟨b,?_,(holds_and_colors I ρ _ _).mpr ⟨(hp e he).mpr rfl,(hq f hf).mpr rfl⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨e,(mem_small e).mpr he,?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨f,(mem_small f).mpr hf,by simp [hβ,b]⟩

end MetricMSO.Builder

end


section

namespace MetricMSO.Builder
open SPSyntax SPSemantics

private theorem arcEps_bound {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (r z : V) : |arcEps p r z| ≤ 1 := by
  unfold arcEps
  split
  · decide
  · split <;> decide

/-- The sign formula is exactly the signed derivative of an induced arc. -/
theorem holds_eps_iff_arcEps (I : Instance) (ρ : Env I.n)
    (P s t r z : ℕ) (A : Finset (Fin I.n)) (a b x y : Fin I.n)
    (p : I.G.Walk a b) (hp : p.IsPath) (hP : p.support.toFinset = A)
    (hind : ∀ u ∈ A, ∀ v ∈ A, I.G.Adj u v → s(u,v) ∈ p.edges)
    (hA : ρ.s[P]? = some A) (ha : ρ.v[s]? = some a) (hb : ρ.v[t]? = some b)
    (hx : ρ.v[r]? = some x) (hy : ρ.v[z]? = some y)
    (j : ℤ) (hj : |j| ≤ 1) :
    Holds I ρ (eps P s t r z j) ↔ arcEps p x y = j := by
  have hs := forwardCut_arcEps_signs (r := x) (z := y) p hp hP hind
  have hf : Holds I ρ (forw P s t r z) ↔ ForwardCut I.G A a b x y :=
    sat_forw_iff_forwardCut ρ P s t r z A a b x y hA ha hb hx hy
  have hr : Holds I ρ (forw P s t z r) ↔ ForwardCut I.G A a b y x :=
    sat_forw_iff_forwardCut ρ P s t z r A a b y x hA ha hb hy hx
  exact holds_eps_of_forw I ρ P s t r z _ (hf.trans hs.1.symm)
    (hr.trans hs.2.1.symm) ((and_congr (not_congr hf) (not_congr hr)).trans hs.2.2.symm) j hj

/-- Literal Beta is the graph-theoretic arcBeta for paths with their support
and inducedness witnesses. -/
theorem holds_beta_iff_arcBeta (I : Instance) (ρ : Env I.n)
    (η : Bool) (P s t Q u v r z : ℕ) (A B : Finset (Fin I.n)) (a b a' b' x y : Fin I.n)
    (p : I.G.Walk a b) (q : I.G.Walk a' b')
    (hp : p.IsPath) (hq : q.IsPath) (hP : p.support.toFinset = A) (hQ : q.support.toFinset = B)
    (hpind : ∀ w ∈ A, ∀ w' ∈ A, I.G.Adj w w' → s(w,w') ∈ p.edges)
    (hqind : ∀ w ∈ B, ∀ w' ∈ B, I.G.Adj w w' → s(w,w') ∈ q.edges)
    (hA : ρ.s[P]? = some A) (hB : ρ.s[Q]? = some B)
    (ha : ρ.v[s]? = some a) (hb : ρ.v[t]? = some b)
    (ha' : ρ.v[u]? = some a') (hb' : ρ.v[v]? = some b')
    (hx : ρ.v[r]? = some x) (hy : ρ.v[z]? = some y) (j : ℤ) :
    Holds I ρ (beta η j P s t Q u v r z) ↔ arcBeta η p q x y = j := by
  unfold arcBeta
  apply holds_beta_of_eps I ρ η P s t Q u v r z _ _ j
    (arcEps_bound p x y) (arcEps_bound q x y)
  · intro e he
    exact holds_eps_iff_arcEps I ρ P s t r z A a b x y p hp hP hpind hA ha hb hx hy e he
  · intro e he
    exact holds_eps_iff_arcEps I ρ Q u v r z B a' b' x y q hq hQ hqind hB ha' hb' hx hy e he

/-- Complete EqLen semantics on two induced path supports, independently of
the future step translating the resulting modular certificate to equal length. -/
theorem holds_eqLen_iff_arcBeta (I : Instance) (ρ : Env I.n)
    (N C P s t Q u v : ℕ) (hN : 0 < N) (S A B : Finset (Fin I.n)) (a b a' b' : Fin I.n)
    (p : I.G.Walk a b) (q : I.G.Walk a' b')
    (hp : p.IsPath) (hq : q.IsPath) (hP : p.support.toFinset = A) (hQ : q.support.toFinset = B)
    (hpind : ∀ w ∈ A, ∀ w' ∈ A, I.G.Adj w w' → s(w,w') ∈ p.edges)
    (hqind : ∀ w ∈ B, ∀ w' ∈ B, I.G.Adj w w' → s(w,w') ∈ q.edges)
    (hS : ρ.s[C]? = some S) (hA : ρ.s[P]? = some A) (hB : ρ.s[Q]? = some B)
    (ha : ρ.v[s]? = some a) (hb : ρ.v[t]? = some b)
    (ha' : ρ.v[u]? = some a') (hb' : ρ.v[v]? = some b') :
    Holds I ρ (eqLen N C P s t Q u v) ↔
      ∃ (η : Bool) (c : Fin I.n → ZMod N), CyclicWind I N S (arcBeta η p q) c := by
  apply holds_eqLen_of_beta I ρ N C P s t Q u v hN S hS (fun η => arcBeta η p q)
  · intro η x _ y _ _
    have h₁ := abs_le.mp (arcEps_bound p x y)
    have h₂ := abs_le.mp (arcEps_bound q x y)
    unfold arcBeta
    cases η <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_le] <;> omega
  · intro η L _ x y j _ _ _
    let R := {ρ with s := ρ.s ++ L, v := (ρ.v ++ [x]) ++ [y]}
    have hR (k : ℕ) (w : Fin I.n) (h : ρ.v[k]? = some w) : R.v[k]? = some w :=
      get_append_old_colors _ _ _ _ (get_append_old_colors _ _ _ _ h)
    exact holds_beta_iff_arcBeta I R η P s t Q u v ρ.v.length (ρ.v ++ [x]).length
      A B a b a' b' x y p q hp hq hP hQ hpind hqind
      (get_append_old_colors _ _ _ _ hA) (get_append_old_colors _ _ _ _ hB)
      (hR _ _ ha) (hR _ _ hb) (hR _ _ ha') (hR _ _ hb')
      (get_append_first_colors _ _ _) (get_here_colors _ _) j

end MetricMSO.Builder

end


section

namespace MetricMSO
namespace Builder

private def ShapePlain (b : Builder) : Prop := ∀ d, IsMSO1 (b d)

private theorem shape_plain_atom {φ : Formula}
    (h : IsMSO1 φ) : ShapePlain (atom φ) := fun _ => h
private theorem shape_plain_mem (x X : ℕ) : ShapePlain (memV x X) := shape_plain_atom ⟨rfl,rfl,rfl⟩
private theorem shape_plain_adj (x y : ℕ) : ShapePlain (adj x y) := shape_plain_atom ⟨rfl,rfl,rfl⟩
private theorem shape_plain_eq (x y : ℕ) : ShapePlain (eqV x y) := shape_plain_atom ⟨rfl,rfl,rfl⟩
private theorem shape_plain_tt : ShapePlain (atom Formula.tt) := shape_plain_atom ⟨rfl,rfl,rfl⟩
private theorem shape_plain_ff : ShapePlain (atom .ff) := shape_plain_atom ⟨rfl,rfl,rfl⟩
private theorem shape_plain_neg {b : Builder} (h : ShapePlain b) : ShapePlain (neg b) := fun d => h d
private theorem shape_plain_and {a b : Builder} (ha : ShapePlain a) (hb : ShapePlain b) :
    ShapePlain (and a b) := by
  intro d
  rcases ha d with ⟨has,han,hac⟩
  rcases hb d with ⟨hbs,hbn,hbc⟩
  simp [IsMSO1, and, Formula.noMetric, Formula.isCMSO1, Formula.noCard, han,has,hac,hbn,hbs,hbc]
private theorem shape_plain_or {a b : Builder} (ha : ShapePlain a) (hb : ShapePlain b) :
    ShapePlain (or a b) := shape_plain_neg (shape_plain_and (shape_plain_neg ha) (shape_plain_neg hb))
private theorem shape_plain_imp {a b : Builder} (ha : ShapePlain a) (hb : ShapePlain b) :
    ShapePlain (imp a b) := shape_plain_neg (shape_plain_and ha (shape_plain_neg hb))
private theorem shape_plain_exV {k : ℕ → Builder} (hk : ∀ x, ShapePlain (k x)) :
    ShapePlain (exV k) := fun d => hk d.1 _
private theorem shape_plain_exVS {k : ℕ → Builder} (hk : ∀ x, ShapePlain (k x)) :
    ShapePlain (exVS k) := fun d => hk d.2 _
private theorem shape_plain_allV {k : ℕ → Builder} (hk : ∀ x, ShapePlain (k x)) :
    ShapePlain (allV k) := shape_plain_neg (shape_plain_exV fun x => shape_plain_neg (hk x))
private theorem shape_plain_allVS {k : ℕ → Builder} (hk : ∀ x, ShapePlain (k x)) :
    ShapePlain (allVS k) := shape_plain_neg (shape_plain_exVS fun x => shape_plain_neg (hk x))
private theorem shape_plain_exVSn (m : ℕ) {k : (ℕ → ℕ) → Builder} (hk : ∀ C, ShapePlain (k C)) :
    ShapePlain (exVSn m k) := by
  induction m generalizing k with
  | zero => exact hk _
  | succ m ih => exact shape_plain_exVS fun x => ih (fun C => hk _)

private theorem shape_plain_bigOr {l : List Builder} (hl : ∀ b ∈ l, ShapePlain b) : ShapePlain (bigOr l) := by
  induction l with
  | nil => exact shape_plain_ff
  | cons b bs ih =>
    exact shape_plain_or (hl b (List.mem_cons_self ..)) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
private theorem shape_plain_bigAnd {l : List Builder} (hl : ∀ b ∈ l, ShapePlain b) : ShapePlain (bigAnd l) := by
  induction l with
  | nil => exact shape_plain_tt
  | cons b bs ih =>
    exact shape_plain_and (hl b (List.mem_cons_self ..)) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

private theorem shape_plain_bigOr_ofFn {n : ℕ} {g : Fin n → Builder} (hg : ∀ i, ShapePlain (g i)) :
    ShapePlain (bigOr (List.ofFn g)) := by
  apply shape_plain_bigOr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hg i
private theorem shape_plain_bigAnd_ofFn {n : ℕ} {g : Fin n → Builder} (hg : ∀ i, ShapePlain (g i)) :
    ShapePlain (bigAnd (List.ofFn g)) := by
  apply shape_plain_bigAnd
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hg i
private theorem shape_plain_bigOr_map {α : Type} {f : α → Builder} {l : List α}
    (hf : ∀ x, ShapePlain (f x)) : ShapePlain (bigOr (l.map f)) := by
  apply shape_plain_bigOr
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  exact hf x


private theorem shape_plain_subset (Y P : ℕ) : ShapePlain (subset Y P) := by
  unfold subset
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem shape_plain_conn (P : ℕ) : ShapePlain (conn P) := by
  unfold conn
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  exact shape_plain_subset _ _
private theorem shape_plain_deg1 (x P : ℕ) : ShapePlain (deg1 x P) := by
  unfold deg1
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem shape_plain_deg2 (x P : ℕ) : ShapePlain (deg2 x P) := by
  unfold deg2
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem shape_plain_path (P s t : ℕ) : ShapePlain (path P s t) := by
  unfold path
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact shape_plain_conn _ | exact shape_plain_deg1 _ _ | exact shape_plain_deg2 _ _
private theorem shape_plain_part (M : ℕ) (C : ℕ → ℕ) : ShapePlain (part M C) := by
  unfold part
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem shape_plain_adm (M : ℕ) (C : ℕ → ℕ) : ShapePlain (adm M C) := by
  unfold adm
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem shape_plain_orient (M P t : ℕ) (C : ℕ → ℕ) : ShapePlain (orient M P t C) := by
  unfold orient
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem shape_plain_certSP (M P s t : ℕ) : ShapePlain (certSP M P s t) := by
  unfold certSP
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact shape_plain_path _ _ _ | exact shape_plain_part _ _ | exact shape_plain_adm _ _ | exact shape_plain_orient _ _ _ _

private theorem shape_plain_cycle (C : ℕ) : ShapePlain (cycle C) := by
  unfold cycle
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact shape_plain_conn _ | exact shape_plain_deg2 _ _
private theorem shape_plain_arc (C P a b : ℕ) : ShapePlain (arc C P a b) :=
  shape_plain_and (shape_plain_path _ _ _) (shape_plain_subset _ _)
private theorem shape_plain_isometric (M C : ℕ) : ShapePlain (isometric M C) := by
  unfold isometric
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact shape_plain_cycle _ | exact shape_plain_arc _ _ _ _ | exact shape_plain_certSP _ _ _ _
private theorem shape_plain_forw (P a b r z : ℕ) : ShapePlain (forw P a b r z) := by
  unfold forw
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  exact shape_plain_subset _ _
private theorem shape_plain_eps (P s t r z : ℕ) (h : ℤ) : ShapePlain (eps P s t r z h) := by
  unfold eps
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals exact shape_plain_forw _ _ _ _ _
private theorem shape_plain_beta (η : Bool) (j : ℤ) (P s t Q u v r z : ℕ) :
    ShapePlain (beta η j P s t Q u v r z) := by
  unfold beta
  apply shape_plain_bigOr
  intro b hb
  obtain ⟨h,_,hh⟩ := List.mem_flatMap.mp hb
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hh
  by_cases hj : (if η then h - k else h + k) = j
  · rw [if_pos hj] at hk
    cases hk
    exact shape_plain_and (shape_plain_eps _ _ _ _ _ _) (shape_plain_eps _ _ _ _ _ _)
  · rw [if_neg hj] at hk
    cases hk
private theorem shape_plain_diff (N : ℕ) (X : ℕ → ℕ) (r z : ℕ) (j : ℤ) :
    ShapePlain (diff N X r z j) := by
      unfold diff
      repeat' first
        | with_reducible apply shape_plain_mem
        | with_reducible apply shape_plain_adj
        | with_reducible apply shape_plain_eq
        | with_reducible apply shape_plain_tt
        | with_reducible apply shape_plain_ff
        | with_reducible apply shape_plain_neg
        | with_reducible apply shape_plain_and
        | with_reducible apply shape_plain_or
        | with_reducible apply shape_plain_imp
        | with_reducible apply shape_plain_exV
        | with_reducible apply shape_plain_exVS
        | with_reducible apply shape_plain_allV
        | with_reducible apply shape_plain_allVS
        | with_reducible apply shape_plain_exVSn
        | with_reducible apply shape_plain_bigOr_ofFn
        | with_reducible apply shape_plain_bigAnd_ofFn
        | with_reducible apply shape_plain_bigOr_map
        | (with_reducible intro)
        | (split)
private theorem shape_plain_wind (η : Bool) (N C P s t Q u v : ℕ) :
    ShapePlain (wind η N C P s t Q u v) := by
  unfold wind
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact shape_plain_part _ _ | exact shape_plain_diff _ _ _ _ _ | exact shape_plain_beta _ _ _ _ _ _ _ _ _ _
private theorem shape_plain_eqLen (N C P s t Q u v : ℕ) : ShapePlain (eqLen N C P s t Q u v) :=
  shape_plain_or (shape_plain_wind _ _ _ _ _ _ _ _ _) (shape_plain_wind _ _ _ _ _ _ _ _ _)
private theorem shape_plain_certEqGC (M C x y u v : ℕ) : ShapePlain (certEqGC M C x y u v) := by
  unfold certEqGC
  repeat' first
    | with_reducible apply shape_plain_mem
    | with_reducible apply shape_plain_adj
    | with_reducible apply shape_plain_eq
    | with_reducible apply shape_plain_tt
    | with_reducible apply shape_plain_ff
    | with_reducible apply shape_plain_neg
    | with_reducible apply shape_plain_and
    | with_reducible apply shape_plain_or
    | with_reducible apply shape_plain_imp
    | with_reducible apply shape_plain_exV
    | with_reducible apply shape_plain_exVS
    | with_reducible apply shape_plain_allV
    | with_reducible apply shape_plain_allVS
    | with_reducible apply shape_plain_exVSn
    | with_reducible apply shape_plain_bigOr_ofFn
    | with_reducible apply shape_plain_bigAnd_ofFn
    | with_reducible apply shape_plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact shape_plain_isometric _ _ | exact shape_plain_arc _ _ _ _ | exact shape_plain_certSP _ _ _ _ | exact shape_plain_eqLen _ _ _ _ _ _ _ _

end Builder

/-- Exact guarded-equidistance replacement lives in plain MSO1, in any context. -/
theorem certEqGC_isMSO1 (M C x y u v dV dS : ℕ) :
    IsMSO1 (certEqGC M C x y u v dV dS) :=
  Builder.shape_plain_certEqGC M C x y u v (dV,dS)


end MetricMSO

end


section

set_option autoImplicit false
open scoped Sym2

namespace MetricMSO

private theorem shortest_data {V : Type} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {a b : V}
    (h : IsShortestPathSet G P a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.support.toFinset = P ∧
      (∀ x ∈ P, ∀ y ∈ P, G.Adj x y → s(x,y) ∈ p.edges) ∧ p.length = G.dist a b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,p,hp,hP,hind,hlen⟩
  · refine ⟨.nil, by simp, by simp, ?_, by simp⟩
    intro x hx y hy e
    simp only [Finset.mem_singleton] at hx hy
    subst x
    subst y
    exact (G.irrefl e).elim
  · exact ⟨p,hp,hP,hind,hlen⟩

private theorem shortest_in_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {a b : V} (h : IsGeodesicCycleSet G S) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ P : Finset V, P ⊆ S ∧ IsShortestPathSet G P a b := by
  by_cases e : a = b
  · subst b
    exact ⟨{a}, Finset.singleton_subset_iff.mpr ha, Or.inl ⟨rfl,rfl⟩⟩
  · exact ((FPTMetric16Isometric.geodesicCycleSet_iff_shortest_arcs G S).mp h).2 a ha b hb e

theorem sat_certEqGC_scoped (M : ℕ) (hM : 3 ≤ M) (I : Instance) (hG : cbl I.G < M)
    (ρ : Env I.n) (C x y u v : ℕ) (S : Finset (Fin I.n)) (a b d e : Fin I.n)
    (hS : ρ.s[C]? = some S) (ha : ρ.v[x]? = some a) (hb : ρ.v[y]? = some b)
    (hd : ρ.v[u]? = some d) (he : ρ.v[v]? = some e) :
    Builder.Holds I ρ (Builder.certEqGC M C x y u v) ↔ EqGC I.G S a b d e := by
  classical
  have hIso : Builder.Holds I ρ (Builder.isometric M C) ↔ IsGeodesicCycleSet I.G S :=
    SPSyntax.sat_isometric_scoped M hM hG ρ C S hS
  rw [Builder.holds_certEqGC_iff_binders ρ M C x y u v S a b d e hS ha hb hd he, hIso]
  unfold EqGC
  have bridge (hcycle : IsGeodesicCycleSet I.G S) (P Q : Finset (Fin I.n)) :
      let σ : Env I.n := {ρ with s := ρ.s ++ [P,Q]}
      let p := ρ.s.length
      let q := p+1
      (Builder.Holds I σ (Builder.arc C p x y) ∧ Builder.Holds I σ (Builder.certSP M p x y) ∧
       Builder.Holds I σ (Builder.arc C q u v) ∧ Builder.Holds I σ (Builder.certSP M q u v) ∧
       Builder.Holds I σ (Builder.eqLen (2*M+1) C p x y q u v)) ↔
      ((P ⊆ S ∧ IsShortestPathSet I.G P a b) ∧ (Q ⊆ S ∧ IsShortestPathSet I.G Q d e) ∧
        I.G.dist a b = I.G.dist d e) := by
    dsimp only
    let σ : Env I.n := {ρ with s := ρ.s ++ [P,Q]}
    let p := ρ.s.length
    let q := p+1
    have hs : σ.s[C]? = some S := Builder.get_append_old_colors _ _ _ _ hS
    have hp : σ.s[p]? = some P := by simp [σ,p]
    have hq : σ.s[q]? = some Q := by simp [σ,q,p]
    have pbridge : (Builder.Holds I σ (Builder.arc C p x y) ∧ Builder.Holds I σ (Builder.certSP M p x y)) ↔
        P ⊆ S ∧ IsShortestPathSet I.G P a b :=
      SPSyntax.sat_arc_and_certSP_scoped M hM hG σ C p x y S P a b hs hp ha hb
    have qbridge : (Builder.Holds I σ (Builder.arc C q u v) ∧ Builder.Holds I σ (Builder.certSP M q u v)) ↔
        Q ⊆ S ∧ IsShortestPathSet I.G Q d e :=
      SPSyntax.sat_arc_and_certSP_scoped M hM hG σ C q u v S Q d e hs hq hd he
    have last (hP : P ⊆ S ∧ IsShortestPathSet I.G P a b) (hQ : Q ⊆ S ∧ IsShortestPathSet I.G Q d e) :
        Builder.Holds I σ (Builder.eqLen (2*M+1) C p x y q u v) ↔ I.G.dist a b = I.G.dist d e := by
      obtain ⟨wp,wpPath,wpSupp,wpInd,wpLen⟩ := shortest_data hP.2
      obtain ⟨wq,wqPath,wqSupp,wqInd,wqLen⟩ := shortest_data hQ.2
      have wpArc : IsArc S wp := ⟨wpPath, fun z hz => hP.1 (wpSupp ▸ List.mem_toFinset.mpr hz)⟩
      have wqArc : IsArc S wq := ⟨wqPath, fun z hz => hQ.1 (wqSupp ▸ List.mem_toFinset.mpr hz)⟩
      rw [Builder.holds_eqLen_iff_arcBeta I σ (2*M+1) C p x y q u v (by omega)
        S P Q a b d e wp wq wpPath wqPath wpSupp wqSupp wpInd wqInd hs hp hq ha hb hd he]
      simp_rw [Builder.cyclicWind_iff_mem]
      rw [← wpLen, ← wqLen]
      exact (fpt16_local_4_2 I.G S hcycle wp wq wpArc wqArc (2*M+1) (by omega) (by omega)).symm
    constructor
    · rintro ⟨f,g,h,i,j⟩
      let hP := pbridge.mp ⟨f,g⟩
      let hQ := qbridge.mp ⟨h,i⟩
      exact ⟨hP,hQ,(last hP hQ).mp j⟩
    · rintro ⟨hP,hQ,j⟩
      obtain ⟨f,g⟩ := pbridge.mpr hP
      obtain ⟨h,i⟩ := qbridge.mpr hQ
      exact ⟨f,g,h,i,(last hP hQ).mpr j⟩
  constructor
  · rintro ⟨hC,haS,hbS,hdS,heS,P,Q,h⟩
    exact ⟨hC,haS,hbS,hdS,heS,((bridge hC P Q).mp h).2.2⟩
  · rintro ⟨hC,haS,hbS,hdS,heS,hlen⟩
    obtain ⟨P,hP⟩ := shortest_in_cycle hC haS hbS
    obtain ⟨Q,hQ⟩ := shortest_in_cycle hC hdS heS
    exact ⟨hC,haS,hbS,hdS,heS,P,Q,(bridge hC P Q).mpr ⟨hP,hQ,hlen⟩⟩

theorem sat_eqgc_iff_certEqGC (M : ℕ) (hM : 3 ≤ M) (I : Instance) (hG : cbl I.G < M)
    (ρ : Env I.n) (C x y u v : ℕ) :
    Sat I ρ (.eqgc C x y u v) ↔ Sat I ρ (certEqGC M C x y u v ρ.v.length ρ.s.length) := by
  constructor
  · intro h
    obtain ⟨S,a,b,d,e,hS,ha,hb,hd,he,h⟩ := h
    exact (sat_certEqGC_scoped M hM I hG ρ C x y u v S a b d e hS ha hb hd he).mpr h
  · intro h
    obtain ⟨S,a,b,d,e,hS,ha,hb,hd,he⟩ := Builder.certEqGC_binds_old_parameters ρ M C x y u v h
    exact ⟨S,a,b,d,e,hS,ha,hb,hd,he,
      (sat_certEqGC_scoped M hM I hG ρ C x y u v S a b d e hS ha hb hd he).mp h⟩

theorem theorem_1_6_local :
    ∃ c : ℕ, ∀ M : ℕ, 3 ≤ M →
      IsMSO1 (certEqGC M 0 0 1 2 3 4 1) ∧
      (certEqGC M 0 0 1 2 3 4 1).length ≤ c * (M + 1) ^ c ∧
      ∀ I : Instance, cbl I.G < M → ∀ (C : Finset (Fin I.n)) (x y u v : Fin I.n),
        (Sat I ⟨[x, y, u, v], [], [C], []⟩ (certEqGC M 0 0 1 2 3 4 1) ↔ EqGC I.G C x y u v) := by
  refine ⟨16, fun M hM => ⟨certEqGC_isMSO1 M 0 0 1 2 3 4 1, ?_, ?_⟩⟩
  · have hk : 5000000 ≤ 16 * (M+1)^13 := by
      have h4 : 4 ≤ M+1 := by omega
      calc
        5000000 ≤ 16 * 4^13 := by decide
        _ ≤ 16 * (M+1)^13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
    calc
      _ ≤ 5000000 * (M+1)^3 := Builder.certEqGC_canonical_length M
      _ ≤ (16 * (M+1)^13) * (M+1)^3 := Nat.mul_le_mul_right _ hk
      _ = 16 * (M+1)^16 := by rw [Nat.mul_assoc, ← pow_add]
  · intro I hG C x y u v
    exact sat_certEqGC_scoped M hM I hG ⟨[x,y,u,v],[],[C],[]⟩ 0 0 1 2 3 C x y u v
      rfl rfl rfl rfl rfl

end MetricMSO

end


section

/-! Structural portion of MetricMSO Lemma 4.3. The concrete atomic certificate
semantics must be established separately; this file makes that dependency
explicit and does not assume it as an axiom. -/

namespace MetricMSO

theorem sat_sigma_of_atoms (M : ℕ) (I : Instance)
    (hSP : ∀ (ρ : Env I.n) (P s t : ℕ),
      Sat I ρ (.sp P s t) ↔ Sat I ρ (certSP M P s t ρ.v.length ρ.s.length))
    (hEqGC : ∀ (ρ : Env I.n) (C x y u v : ℕ),
      Sat I ρ (.eqgc C x y u v) ↔ Sat I ρ (certEqGC M C x y u v ρ.v.length ρ.s.length))
    (φ : Formula) (dV dS : ℕ) (ρ : Env I.n)
    (hV : ρ.v.length = dV) (hS : ρ.s.length = dS) :
    Sat I ρ φ ↔ Sat I ρ (sigma M φ dV dS) := by
  induction φ generalizing dV dS ρ with
  | sp P s t => simpa only [sigma, hV, hS] using hSP ρ P s t
  | eqgc C x y u v => simpa only [sigma, hV, hS] using hEqGC ρ C x y u v
  | neg φ ih => exact not_congr (ih _ _ _ hV hS)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ _ _ _ hV hS) (ih₂ _ _ _ hV hS)
  | exV φ ih =>
    simp only [sigma, Sat]
    exact exists_congr fun a => ih _ _ _ (by simp [hV]) hS
  | exVS φ ih =>
    simp only [sigma, Sat]
    exact exists_congr fun S => ih _ _ _ hV (by simp [hS])
  | exE φ ih =>
    simp only [sigma, Sat]
    exact exists_congr fun e => and_congr Iff.rfl (ih _ _ _ hV hS)
  | exES φ ih =>
    simp only [sigma, Sat]
    exact exists_congr fun S => and_congr Iff.rfl (ih _ _ _ hV hS)
  | _ => rfl

theorem sat_sigma_iff_atoms (M : ℕ) (I : Instance) :
    (∀ (φ : Formula) (ρ : Env I.n),
      Sat I ρ φ ↔ Sat I ρ (sigma M φ ρ.v.length ρ.s.length)) ↔
    ((∀ (ρ : Env I.n) (P s t : ℕ),
        Sat I ρ (.sp P s t) ↔ Sat I ρ (certSP M P s t ρ.v.length ρ.s.length)) ∧
     (∀ (ρ : Env I.n) (C x y u v : ℕ),
        Sat I ρ (.eqgc C x y u v) ↔ Sat I ρ (certEqGC M C x y u v ρ.v.length ρ.s.length))) := by
  constructor
  · intro h
    exact ⟨fun ρ P s t => h (.sp P s t) ρ, fun ρ C x y u v => h (.eqgc C x y u v) ρ⟩
  · rintro ⟨hSP, hEqGC⟩ φ ρ
    exact sat_sigma_of_atoms M I hSP hEqGC φ _ _ ρ rfl rfl

end MetricMSO

end


section

namespace MetricMSO
namespace Builder

private def Plain (b : Builder) : Prop :=
  ∀ d, (b d).noMetric = true ∧ (b d).isCMSO1 = true

private theorem plain_atom {φ : Formula}
    (h : φ.noMetric = true ∧ φ.isCMSO1 = true) : Plain (atom φ) := fun _ => h
private theorem plain_mem (x X : ℕ) : Plain (memV x X) := plain_atom ⟨rfl,rfl⟩
private theorem plain_adj (x y : ℕ) : Plain (adj x y) := plain_atom ⟨rfl,rfl⟩
private theorem plain_eq (x y : ℕ) : Plain (eqV x y) := plain_atom ⟨rfl,rfl⟩
private theorem plain_tt : Plain (atom Formula.tt) := plain_atom ⟨rfl,rfl⟩
private theorem plain_ff : Plain (atom .ff) := plain_atom ⟨rfl,rfl⟩
private theorem plain_neg {b : Builder} (h : Plain b) : Plain (neg b) := fun d => h d
private theorem plain_and {a b : Builder} (ha : Plain a) (hb : Plain b) :
    Plain (and a b) := by
  intro d
  rcases ha d with ⟨han,has⟩
  rcases hb d with ⟨hbn,hbs⟩
  simp [and, Formula.noMetric, Formula.isCMSO1, han,has,hbn,hbs]
private theorem plain_or {a b : Builder} (ha : Plain a) (hb : Plain b) :
    Plain (or a b) := plain_neg (plain_and (plain_neg ha) (plain_neg hb))
private theorem plain_imp {a b : Builder} (ha : Plain a) (hb : Plain b) :
    Plain (imp a b) := plain_neg (plain_and ha (plain_neg hb))
private theorem plain_exV {k : ℕ → Builder} (hk : ∀ x, Plain (k x)) :
    Plain (exV k) := fun d => hk d.1 _
private theorem plain_exVS {k : ℕ → Builder} (hk : ∀ x, Plain (k x)) :
    Plain (exVS k) := fun d => hk d.2 _
private theorem plain_allV {k : ℕ → Builder} (hk : ∀ x, Plain (k x)) :
    Plain (allV k) := plain_neg (plain_exV fun x => plain_neg (hk x))
private theorem plain_allVS {k : ℕ → Builder} (hk : ∀ x, Plain (k x)) :
    Plain (allVS k) := plain_neg (plain_exVS fun x => plain_neg (hk x))
private theorem plain_exVSn (m : ℕ) {k : (ℕ → ℕ) → Builder} (hk : ∀ C, Plain (k C)) :
    Plain (exVSn m k) := by
  induction m generalizing k with
  | zero => exact hk _
  | succ m ih => exact plain_exVS fun x => ih (fun C => hk _)

private theorem plain_bigOr {l : List Builder} (hl : ∀ b ∈ l, Plain b) : Plain (bigOr l) := by
  induction l with
  | nil => exact plain_ff
  | cons b bs ih =>
    exact plain_or (hl b (List.mem_cons_self ..)) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
private theorem plain_bigAnd {l : List Builder} (hl : ∀ b ∈ l, Plain b) : Plain (bigAnd l) := by
  induction l with
  | nil => exact plain_tt
  | cons b bs ih =>
    exact plain_and (hl b (List.mem_cons_self ..)) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

private theorem plain_bigOr_ofFn {n : ℕ} {g : Fin n → Builder} (hg : ∀ i, Plain (g i)) :
    Plain (bigOr (List.ofFn g)) := by
  apply plain_bigOr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hg i
private theorem plain_bigAnd_ofFn {n : ℕ} {g : Fin n → Builder} (hg : ∀ i, Plain (g i)) :
    Plain (bigAnd (List.ofFn g)) := by
  apply plain_bigAnd
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hg i
private theorem plain_bigOr_map {α : Type} {f : α → Builder} {l : List α}
    (hf : ∀ x, Plain (f x)) : Plain (bigOr (l.map f)) := by
  apply plain_bigOr
  intro b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  exact hf x


private theorem plain_subset (Y P : ℕ) : Plain (subset Y P) := by
  unfold subset
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem plain_conn (P : ℕ) : Plain (conn P) := by
  unfold conn
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  exact plain_subset _ _
private theorem plain_deg1 (x P : ℕ) : Plain (deg1 x P) := by
  unfold deg1
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem plain_deg2 (x P : ℕ) : Plain (deg2 x P) := by
  unfold deg2
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem plain_path (P s t : ℕ) : Plain (path P s t) := by
  unfold path
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact plain_conn _ | exact plain_deg1 _ _ | exact plain_deg2 _ _
private theorem plain_part (M : ℕ) (C : ℕ → ℕ) : Plain (part M C) := by
  unfold part
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem plain_adm (M : ℕ) (C : ℕ → ℕ) : Plain (adm M C) := by
  unfold adm
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem plain_orient (M P t : ℕ) (C : ℕ → ℕ) : Plain (orient M P t C) := by
  unfold orient
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
private theorem plain_certSP (M P s t : ℕ) : Plain (certSP M P s t) := by
  unfold certSP
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact plain_path _ _ _ | exact plain_part _ _ | exact plain_adm _ _ | exact plain_orient _ _ _ _

private theorem plain_cycle (C : ℕ) : Plain (cycle C) := by
  unfold cycle
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact plain_conn _ | exact plain_deg2 _ _
private theorem plain_arc (C P a b : ℕ) : Plain (arc C P a b) :=
  plain_and (plain_path _ _ _) (plain_subset _ _)
private theorem plain_isometric (M C : ℕ) : Plain (isometric M C) := by
  unfold isometric
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact plain_cycle _ | exact plain_arc _ _ _ _ | exact plain_certSP _ _ _ _
private theorem plain_forw (P a b r z : ℕ) : Plain (forw P a b r z) := by
  unfold forw
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  exact plain_subset _ _
private theorem plain_eps (P s t r z : ℕ) (h : ℤ) : Plain (eps P s t r z h) := by
  unfold eps
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals exact plain_forw _ _ _ _ _
private theorem plain_beta (η : Bool) (j : ℤ) (P s t Q u v r z : ℕ) :
    Plain (beta η j P s t Q u v r z) := by
  unfold beta
  apply plain_bigOr
  intro b hb
  obtain ⟨h,_,hh⟩ := List.mem_flatMap.mp hb
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hh
  by_cases hj : (if η then h - k else h + k) = j
  · rw [if_pos hj] at hk
    cases hk
    exact plain_and (plain_eps _ _ _ _ _ _) (plain_eps _ _ _ _ _ _)
  · rw [if_neg hj] at hk
    cases hk
private theorem plain_diff (N : ℕ) (X : ℕ → ℕ) (r z : ℕ) (j : ℤ) :
    Plain (diff N X r z j) := by
      unfold diff
      repeat' first
        | with_reducible apply plain_mem
        | with_reducible apply plain_adj
        | with_reducible apply plain_eq
        | with_reducible apply plain_tt
        | with_reducible apply plain_ff
        | with_reducible apply plain_neg
        | with_reducible apply plain_and
        | with_reducible apply plain_or
        | with_reducible apply plain_imp
        | with_reducible apply plain_exV
        | with_reducible apply plain_exVS
        | with_reducible apply plain_allV
        | with_reducible apply plain_allVS
        | with_reducible apply plain_exVSn
        | with_reducible apply plain_bigOr_ofFn
        | with_reducible apply plain_bigAnd_ofFn
        | with_reducible apply plain_bigOr_map
        | (with_reducible intro)
        | (split)
private theorem plain_wind (η : Bool) (N C P s t Q u v : ℕ) :
    Plain (wind η N C P s t Q u v) := by
  unfold wind
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact plain_part _ _ | exact plain_diff _ _ _ _ _ | exact plain_beta _ _ _ _ _ _ _ _ _ _
private theorem plain_eqLen (N C P s t Q u v : ℕ) : Plain (eqLen N C P s t Q u v) :=
  plain_or (plain_wind _ _ _ _ _ _ _ _ _) (plain_wind _ _ _ _ _ _ _ _ _)
private theorem plain_certEqGC (M C x y u v : ℕ) : Plain (certEqGC M C x y u v) := by
  unfold certEqGC
  repeat' first
    | with_reducible apply plain_mem
    | with_reducible apply plain_adj
    | with_reducible apply plain_eq
    | with_reducible apply plain_tt
    | with_reducible apply plain_ff
    | with_reducible apply plain_neg
    | with_reducible apply plain_and
    | with_reducible apply plain_or
    | with_reducible apply plain_imp
    | with_reducible apply plain_exV
    | with_reducible apply plain_exVS
    | with_reducible apply plain_allV
    | with_reducible apply plain_allVS
    | with_reducible apply plain_exVSn
    | with_reducible apply plain_bigOr_ofFn
    | with_reducible apply plain_bigAnd_ofFn
    | with_reducible apply plain_bigOr_map
    | (with_reducible intro)
    | (split)
  all_goals first | exact plain_isometric _ _ | exact plain_arc _ _ _ _ | exact plain_certSP _ _ _ _ | exact plain_eqLen _ _ _ _ _ _ _ _

end Builder

/-- Both replacement formulas belong to ordinary MSO syntax insofar as they
contain neither metric atoms nor edge-sort operations. -/
theorem sigma_syntax (M : ℕ) (φ : Formula) (dV dS : ℕ) :
    NoMetric (sigma M φ dV dS) ∧
    (IsCMSO1 φ → IsCMSO1 (sigma M φ dV dS)) := by
  induction φ generalizing dV dS with
  | sp P s t =>
    obtain ⟨hn,hc⟩ := Builder.plain_certSP M P s t (dV, dS)
    exact ⟨hn, fun _ => hc⟩
  | eqgc C x y u v =>
    obtain ⟨hn,hc⟩ := Builder.plain_certEqGC M C x y u v (dV, dS)
    exact ⟨hn, fun _ => hc⟩
  | neg φ ih => exact ih _ _
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨hn₁,hc₁⟩ := ih₁ dV dS
    obtain ⟨hn₂,hc₂⟩ := ih₂ dV dS
    simp only [NoMetric, IsCMSO1, sigma, Formula.noMetric, Formula.isCMSO1,
      Bool.and_eq_true] at *
    exact ⟨⟨hn₁, hn₂⟩, fun h => ⟨hc₁ h.1, hc₂ h.2⟩⟩
  | exV φ ih => exact ih _ _
  | exVS φ ih => exact ih _ _
  | exE φ ih => exact ⟨(ih _ _).1, id⟩
  | exES φ ih => exact ⟨(ih _ _).1, id⟩
  | _ => exact ⟨rfl,id⟩

end MetricMSO

end


section

namespace MetricMSO

private theorem nat_weaken {n b : ℕ} (hb : 1 ≤ b) : n ≤ n * b := by
  simpa using Nat.mul_le_mul_left n hb

private theorem join_unary {n n' a b : ℕ} (hn : n' ≤ n * a) (hab : a ≤ b) (hb : 1 ≤ b) :
    5 + n' ≤ (5 + n) * b := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (nat_weaken hb) (hn.trans (Nat.mul_le_mul_left _ hab))

private theorem join_binary {n m n' m' a a' b : ℕ} (hn : n' ≤ n * a) (hm : m' ≤ m * a')
    (hab : a ≤ b) (hab' : a' ≤ b) (hb : 1 ≤ b) :
    5 + n' + m' ≤ (5 + n + m) * b := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (join_unary hn hab hb)
    (hm.trans (Nat.mul_le_mul_left _ hab'))

private theorem len_neg (φ : Formula) : φ.neg.length = 5 + φ.length := by
  simp [Formula.length, Formula.encode, Formula.tag]

private theorem len_exV (φ : Formula) : φ.exV.length = 5 + φ.length := by
  simp [Formula.length, Formula.encode, Formula.tag]

private theorem len_exVS (φ : Formula) : φ.exVS.length = 5 + φ.length := by
  simp [Formula.length, Formula.encode, Formula.tag]

private theorem len_exE (φ : Formula) : φ.exE.length = 5 + φ.length := by
  simp [Formula.length, Formula.encode, Formula.tag]

private theorem len_exES (φ : Formula) : φ.exES.length = 5 + φ.length := by
  simp [Formula.length, Formula.encode, Formula.tag]

private theorem len_and (φ ψ : Formula) : (φ.and ψ).length = 5 + φ.length + ψ.length := by
  simp [Formula.length, Formula.encode, Formula.tag, Nat.add_assoc]

/-- Structural length audit: proving the length bounds of the two literal
replacement formulas is sufficient for every formula. The child context may
grow under quantification but it grows by less than the binary tag costs. -/
theorem sigma_length_of_atoms (M : ℕ) (g : ℕ → ℕ) (hg : Monotone g)
    (h₁ : ∀ n, 1 ≤ g n)
    (hSP : ∀ P s t dV dS : ℕ,
      (certSP M P s t dV dS).length ≤
        (Formula.sp P s t).length * g ((Formula.sp P s t).length + M + dV + dS + 1))
    (hEq : ∀ C x y u v dV dS : ℕ,
      (certEqGC M C x y u v dV dS).length ≤
        (Formula.eqgc C x y u v).length *
          g ((Formula.eqgc C x y u v).length + M + dV + dS + 1))
    (φ : Formula) (dV dS : ℕ) :
    (sigma M φ dV dS).length ≤ φ.length * g (φ.length + M + dV + dS + 1) := by
  induction φ generalizing dV dS with
  | sp P s t => exact hSP P s t dV dS
  | eqgc C x y u v => exact hEq C x y u v dV dS
  | neg φ ih =>
    simp only [sigma, len_neg]
    exact join_unary (ih _ _) (hg (by omega)) (h₁ _)
  | and φ ψ ih₁ ih₂ =>
    simp only [sigma, len_and]
    exact join_binary (ih₁ _ _) (ih₂ _ _) (hg (by omega)) (hg (by omega)) (h₁ _)
  | exV φ ih =>
    simp only [sigma, len_exV]
    exact join_unary (ih _ _) (hg (by omega)) (h₁ _)
  | exVS φ ih =>
    simp only [sigma, len_exVS]
    exact join_unary (ih _ _) (hg (by omega)) (h₁ _)
  | exE φ ih =>
    simp only [sigma, len_exE]
    exact join_unary (ih _ _) (hg (by omega)) (h₁ _)
  | exES φ ih =>
    simp only [sigma, len_exES]
    exact join_unary (ih _ _) (hg (by omega)) (h₁ _)
  | _ => exact nat_weaken (h₁ _)

end MetricMSO

end


section

namespace MetricMSO

private def sizeEnvelope (n : ℕ) : ℕ := 5000000 * (max n 1)^3

private theorem sizeEnvelope_mono : Monotone sizeEnvelope := by
  intro n m h
  unfold sizeEnvelope
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max h (le_refl _)) _)

private theorem one_le_sizeEnvelope (n : ℕ) : 1 ≤ sizeEnvelope n := by
  have h : 1 ≤ (max n 1)^3 := by
    simpa using Nat.pow_le_pow_left (Nat.le_max_right n 1) 3
  unfold sizeEnvelope
  have hm := Nat.mul_le_mul_left 5000000 h
  omega

private theorem sp_pos (P s t : ℕ) : 1 ≤ (Formula.sp P s t).length := by
  simp [Formula.length, Formula.encode, Formula.tag]
  omega

private theorem eqgc_pos (C x y u v : ℕ) : 1 ≤ (Formula.eqgc C x y u v).length := by
  simp [Formula.length, Formula.encode, Formula.tag]
  omega

private theorem sp_size_bound (M P s t dV dS : ℕ) :
    (certSP M P s t dV dS).length ≤
      (Formula.sp P s t).length * sizeEnvelope ((Formula.sp P s t).length + M + dV + dS + 1) := by
  let n := (Formula.sp P s t).length + M + dV + dS + 1
  change (certSP M P s t dV dS).length ≤ (Formula.sp P s t).length * sizeEnvelope n
  calc
    _ ≤ 20000*n^3 := Builder.certSP_atom_length M P s t dV dS
    _ ≤ sizeEnvelope n :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_max_left n 1) _)
    _ ≤ _ := by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (sizeEnvelope n) (sp_pos P s t)

private theorem eqgc_size_bound (M C x y u v dV dS : ℕ) :
    (certEqGC M C x y u v dV dS).length ≤
      (Formula.eqgc C x y u v).length *
        sizeEnvelope ((Formula.eqgc C x y u v).length + M + dV + dS + 1) := by
  let n := (Formula.eqgc C x y u v).length + M + dV + dS + 1
  change (certEqGC M C x y u v dV dS).length ≤ (Formula.eqgc C x y u v).length * sizeEnvelope n
  calc
    _ ≤ 5000000*n^3 := Builder.certEqGC_atom_length M C x y u v dV dS
    _ ≤ sizeEnvelope n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_max_left n 1) _)
    _ ≤ _ := by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (sizeEnvelope n) (eqgc_pos C x y u v)

/-- Explicit global quartic estimate on the exact serialized translation. -/
theorem sigma_length_quartic (M : ℕ) (φ : Formula) (dV dS : ℕ) :
    (sigma M φ dV dS).length ≤ 5000000 * (φ.length + M + dV + dS + 1)^4 := by
  let n := φ.length + M + dV + dS + 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hφ : φ.length ≤ n := by dsimp [n]; omega
  calc
    _ ≤ φ.length * sizeEnvelope n :=
      sigma_length_of_atoms M sizeEnvelope sizeEnvelope_mono one_le_sizeEnvelope
        (sp_size_bound M) (eqgc_size_bound M) φ dV dS
    _ ≤ n * sizeEnvelope n := Nat.mul_le_mul_right _ hφ
    _ = 5000000 * n^4 := by
      rw [sizeEnvelope, max_eq_left hn, pow_succ n 3]
      ac_rfl

/-- Exactly the uniform length conjunct of Lemma 4.3, with its coefficient
and exponent required to be the same natural constant. -/
theorem sigma_length_uniform :
    ∃ c : ℕ, ∀ M : ℕ, 3 ≤ M → ∀ (φ : Formula) (dV dS : ℕ),
      (sigma M φ dV dS).length ≤ c * (φ.length + M + dV + dS + 1)^c := by
  refine ⟨16, fun M hM φ dV dS => ?_⟩
  let n := φ.length + M + dV + dS + 1
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hK : 5000000 ≤ 16 * n^12 :=
    (by decide : 5000000 ≤ 16 * (4 : ℕ)^12).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  calc
    _ ≤ 5000000 * n^4 := sigma_length_quartic M φ dV dS
    _ ≤ (16 * n^12) * n^4 := Nat.mul_le_mul_right _ hK
    _ = 16 * n^16 := by rw [Nat.mul_assoc, ← pow_add]



end MetricMSO

end


section
namespace MetricMSO

/-- The full published statement of Lemma 4.3, reduced to its remaining
EqGC atomic semantic equivalence, including arbitrary environments. -/
theorem lemma_4_3_of_eqgc
    (hEqGC : ∀ (M : ℕ), 3 ≤ M → ∀ (I : Instance), cbl I.G < M →
       ∀ (ρ : Env I.n) (C x y u v : ℕ),
        Sat I ρ (.eqgc C x y u v) ↔
          Sat I ρ (certEqGC M C x y u v ρ.v.length ρ.s.length)) :
    ∃ c : ℕ, ∀ M : ℕ, 3 ≤ M → ∀ (φ : Formula) (dV dS : ℕ),
      NoMetric (sigma M φ dV dS) ∧
      (IsCMSO1 φ → IsCMSO1 (sigma M φ dV dS)) ∧
      (sigma M φ dV dS).length ≤ c * (φ.length + M + dV + dS + 1) ^ c ∧
      ∀ I : Instance, cbl I.G < M → ∀ ρ : Env I.n, ρ.v.length = dV → ρ.s.length = dS →
        (Sat I ρ φ ↔ Sat I ρ (sigma M φ dV dS)) := by
  obtain ⟨c, hlen⟩ := sigma_length_uniform
  refine ⟨c, fun M hM φ dV dS => ?_⟩
  obtain ⟨hn, hs⟩ := sigma_syntax M φ dV dS
  refine ⟨hn, hs, hlen M hM φ dV dS, fun I hG ρ hV hS => ?_⟩
  exact sat_sigma_of_atoms M I (SPSyntax.sat_sp_iff_certSP M hM I hG)
    (hEqGC M hM I hG) φ dV dS ρ hV hS


end MetricMSO

end
open MetricMSO

theorem solution :
    ∃ c : ℕ, ∀ M : ℕ, 3 ≤ M → ∀ (φ : Formula) (dV dS : ℕ),
      NoMetric (sigma M φ dV dS) ∧
      (IsCMSO1 φ → IsCMSO1 (sigma M φ dV dS)) ∧
      (sigma M φ dV dS).length ≤ c * (φ.length + M + dV + dS + 1) ^ c ∧
      ∀ I : Instance, cbl I.G < M → ∀ ρ : Env I.n, ρ.v.length = dV → ρ.s.length = dS →
        (Sat I ρ φ ↔ Sat I ρ (sigma M φ dV dS)) := by exact lemma_4_3_of_eqgc sat_eqgc_iff_certEqGC


