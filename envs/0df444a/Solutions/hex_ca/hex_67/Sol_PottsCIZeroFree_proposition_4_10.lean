-- Prove2me | solution 1 for PottsCIZeroFree.proposition_4_10
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T13:32:55.561488+00:00
-- url     : https://prove2.me/submissions/07a23322-be80-46ce-b8e1-96a89b933237

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_5e.hex_59.Def_PottsCIZeroFree_CouplingIndependent
import Definitions.hex_1c.hex_a1.Def_PottsCIZeroFree_softKernel

/-!
# Proposition 4.10 (conditional hard estimate)

Part I below is a transplant of the complete proof of
`ZeroFreeness.hardStep_W_drift_le` from the Lean formalization
https://github.com/KeShih/coupling-independence-implies-zero-freeness
(its dependency closure of 39 modules, in topological order, each module in its
own `section`).  The `import` lines were removed, one word in one docstring was changed,
declarations that the final theorem does not use were deleted, and
the two exhaustive `decide` checks of the Vigoda charge certificate were
replaced by an equivalent kernel-checked factorisation through per-family bounds.  Part II bridges the
repository definitions to the platform definitions.
For compile speed, some proofs were also rewritten without changing any statement: most
`simp`/`simpa` calls are now the `simp only` calls reported by `simp?`, and `nlinarith` calls
that `linarith` already closes are now `linarith`.
-/

-- Linters only produce warnings; they are switched off to keep the compile time low.
set_option linter.all false

-- ===== transplanted module ZeroFreeness.Coupling.Foundations.FinDist =====
section

/-!
# Finite distributions, couplings, and optimal transport cost

Foundations for the Wasserstein–Hamming machinery of the note
"A Self-Contained Hamming-CI Proof for the Antiferromagnetic Potts Model on the
Whole Interval" (Section 1 and Section 5).

We work with probability distributions on finite types, represented by real
weight functions.  `W d μ ν` is the optimal transport cost between `μ` and `ν`
for a cost function `d`, defined as an infimum over couplings; for `d` the
Hamming distance this is the quantity `W_Ham` of the paper.

Main results:

* `PottsCI.FinDist.W_le_cost`, `le_W`: the defining bounds of the infimum;
* `PottsCI.FinDist.W_triangle`: the triangle inequality, via the gluing
  construction `Coupling.glue`;
* `PottsCI.FinDist.W_bind_le`: transport between two one-step laws is bounded
  by the coupled average of pointwise transports;
* `PottsCI.FinDist.W_bind_contract`: a pointwise one-step contraction
  estimate lifts to arbitrary starting distributions;
* `PottsCI.FinDist.stationary_comparison`: Lemma 5.1 of the paper.
-/

namespace PottsCI

open Finset

variable {S : Type*} {T : Type*} {U : Type*} {S' : Type*} {T' : Type*}
variable [Fintype S] [Fintype T] [Fintype U] [Fintype S'] [Fintype T']

/-- A probability distribution on a finite type, with real weights. -/
@[ext]
structure FinDist (S : Type*) [Fintype S] where
  /-- The weight (probability mass) function. -/
  w : S → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

namespace FinDist

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def uniform (S : Type*) [Fintype S] [Nonempty S] : FinDist S where
  w := fun _ => (Fintype.card S : ℝ)⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- Point mass at `x₀`. -/
def pure [DecidableEq S] (x₀ : S) : FinDist S where
  w := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split <;> norm_num
  sum_one := by simp only [sum_ite_eq', mem_univ, ↓reduceIte]

/-- Push a distribution through a probability kernel: the law after one step of
the kernel `K` started from `μ`.  This is `μ P` in matrix notation. -/
def bind (μ : FinDist S) (K : S → FinDist T) : FinDist T where
  w := fun y => ∑ x, μ.w x * (K x).w y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact μ.sum_one

@[simp] lemma bind_w (μ : FinDist S) (K : S → FinDist T) (y : T) :
    (μ.bind K).w y = ∑ x, μ.w x * (K x).w y := rfl

/-- A coupling of two finite distributions: a joint distribution with the
prescribed marginals. -/
structure Coupling (μ : FinDist S) (ν : FinDist T) where
  /-- The joint weight function. -/
  w : S → T → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  sum_row : ∀ x, ∑ y, w x y = μ.w x
  sum_col : ∀ y, ∑ x, w x y = ν.w y

namespace Coupling

variable {μ : FinDist S} {ν : FinDist T} {ρ : FinDist U}

/-- Total mass of a coupling is `1`. -/
lemma total_mass (γ : Coupling μ ν) : ∑ x, ∑ y, γ.w x y = 1 := by
  simp_rw [γ.sum_row]; exact μ.sum_one

/-- Transportation cost of a coupling against a cost function. -/
def cost (γ : Coupling μ ν) (d : S → T → ℝ) : ℝ := ∑ x, ∑ y, γ.w x y * d x y

end Coupling

/-! ## The optimal transport cost -/

section Wlemmas

variable {d : S → T → ℝ} {μ : FinDist S} {ν : FinDist T}

end Wlemmas

/-! ## Stationary comparison (Lemma 5.1 of the paper) -/

end FinDist

end PottsCI

end -- module ZeroFreeness.Coupling.Foundations.FinDist

-- ===== transplanted module ZeroFreeness.Potts.Model.Real.Model =====
section

/-!
# The finite Potts model with pinned boundary data

This file contains only the elementary model layer used by the coupling-
independence arguments.  A pinning is represented by its graph of free
vertices and, at each free vertex, the number of pinned neighbours of each
colour.  We define the soft Potts weight, partition function, normalized Gibbs
law, and the hard endpoint.

The final part proves a self-contained finite greedy list-colouring theorem and
uses it to establish hard feasibility when the number of colours is at least
the maximum constraint degree plus two.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

namespace PinningData

/-! ## Soft Potts weights -/

/-! ## The hard endpoint -/

/-! ## A finite greedy list-colouring theorem -/

end PinningData

end PottsCI

end -- module ZeroFreeness.Potts.Model.Real.Model

-- ===== transplanted module ZeroFreeness.Potts.Model.Real.ActiveConstraints =====
section

/-!
# Active constraints for the soft Potts model

This file formalizes the elementary soft-to-hard expansion used by the
near-Vigoda and Carlson--Vigoda coupling arguments.  Every free edge is one
physical constraint, while a boundary colour of multiplicity `m` contributes
`m` separately labelled constraint occurrences.  Expanding

`x * 1[equality] + 1 * 1[inequality] = x + (1-x) * 1[inequality]`

over those occurrences gives an exact sum over active sets.  This module also
identifies the normalized conditional spin law with the uniform law on its
hard fibre.  Component-flip arguments remain in the model-specific coupling
modules.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

/-! ## The normalized conditional law -/

end PinningData

end PottsCI

end -- module ZeroFreeness.Potts.Model.Real.ActiveConstraints

-- ===== transplanted module ZeroFreeness.Potts.Model.Real.SoftKernel =====
section

/-!
# The active-constraint soft kernel

This file formalizes the probabilistic composition used in the soft Potts
coupling arguments.  At a strictly positive parameter, one update first
samples the active constraints conditional on the present colouring, then
runs an arbitrary Markov kernel that preserves the uniform law on the
resulting hard fibre, and finally forgets the active set.

The proof is finite and exact.  Active sets of zero joint mass are allowed:
their transition kernel may be arbitrary, since the conditional active-set
law never selects them.  No irreducibility or reversibility assumption is
needed.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V C : Type*}
variable [Fintype V] [Fintype C]

namespace PinningData

end PinningData

end PottsCI

end -- module ZeroFreeness.Potts.Model.Real.SoftKernel

-- ===== transplanted module ZeroFreeness.Coupling.Foundations.PathCoupling =====
section

/-!
# Hamming distance, path coupling, and the total-variation bound

The Hamming metric on configuration spaces `V → C`, the path-coupling
argument (one-step contraction for adjacent configurations extends to
arbitrary pairs, and then to arbitrary starting distributions), and the
maximal-coupling bound `W ≤ B·‖μ − ν‖₁/2` used for the `x → 0` limit
(`EndpointContinuity`) and in CLMM Lemma 5.13 (`SphereCoupling`).
-/

namespace PottsCI

open Finset

variable {V : Type*} {C : Type*} [Fintype V] [DecidableEq C]

/-- Hamming distance between two configurations, as a natural number. -/
def hamCard (x y : V → C) : ℕ := (Finset.univ.filter fun u => x u ≠ y u).card

/-- Hamming distance as a real-valued cost function; this is the `Ham` of the
paper, and `FinDist.W ham` is the paper's `W_Ham`. -/
def ham (x y : V → C) : ℝ := hamCard x y

lemma hamCard_self (x : V → C) : hamCard x x = 0 := by simp only [hamCard, ne_eq, not_true_eq_false,
    filter_false, card_empty]

lemma ham_self (x : V → C) : ham x x = 0 := by simp only [ham, hamCard_self, CharP.cast_eq_zero]

lemma hamCard_comm (x y : V → C) : hamCard x y = hamCard y x := by
  unfold hamCard
  congr 1
  ext u
  simp only [ne_eq, mem_filter, mem_univ, true_and, ne_comm]

lemma ham_comm (x y : V → C) : ham x y = ham y x := by
  unfold ham; rw [hamCard_comm]

lemma hamCard_triangle [DecidableEq V] (x y z : V → C) :
    hamCard x z ≤ hamCard x y + hamCard y z := by
  unfold hamCard
  have hsub : (Finset.univ.filter fun u => x u ≠ z u)
      ⊆ (Finset.univ.filter fun u => x u ≠ y u) ∪ (Finset.univ.filter fun u => y u ≠ z u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    exact hu (hcon.1.trans hcon.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma ham_triangle [DecidableEq V] (x y z : V → C) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  exact_mod_cast hamCard_triangle x y z

/-! ## The maximal-coupling (total variation) bound -/

end PottsCI

end -- module ZeroFreeness.Coupling.Foundations.PathCoupling

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.ComponentCoupling =====
section

/-!
# Components and hard flip kernels for the near-Vigoda argument

This file formalizes the graph-theoretic layer below the one-step
near-Vigoda coupling.  In particular it supplies:

* two-colour components and component swaps;
* preservation of proper list-colourings and the double-flip identity;
* the Vigoda proposal kernel, reversibility, and stationarity on a hard fibre;
* the Hamming bounds used to complete a partial coupling;
* an exact structural interface for two active instances which agree away
  from their unique disagreement vertex.

The global, cross-proposal allocation of root-containing and off-root flip
masses is not asserted here; it is proved later, as
`conditionalHardCouplingEstimate` in `PottsCITheorem`.
-/

namespace PottsCI
namespace Vigoda

open Finset

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V C : Type*}
variable [Fintype V] [Fintype C]

/-! ## Hard list instances and two-colour components -/

/-- A finite graph together with the allowed colour list at every vertex. -/
structure HardListInstance (V C : Type*) where
  graph : SimpleGraph V
  list : V → Finset C

/-- Proper list-colourings of a hard instance. -/
def HardListInstance.IsProper (F : HardListInstance V C) (X : V → C) : Prop :=
  (∀ u v, F.graph.Adj u v → X u ≠ X v) ∧ ∀ u, X u ∈ F.list u

/-- Alternating adjacency for the colour pair `c₁,c₂`. -/
def alternatingAdj (G : SimpleGraph V) (X : V → C) (c₁ c₂ : C) (u v : V) : Prop :=
  G.Adj u v ∧ ((X u = c₁ ∧ X v = c₂) ∨ (X u = c₂ ∧ X v = c₁))

lemma alternatingAdj_comm_colours {G : SimpleGraph V} {X : V → C} {c₁ c₂ : C} {u v : V} :
    alternatingAdj G X c₁ c₂ u v ↔ alternatingAdj G X c₂ c₁ u v := by
  unfold alternatingAdj
  tauto

lemma alternatingAdj_symm {G : SimpleGraph V} {X : V → C} {c₁ c₂ : C} {u v : V}
    (h : alternatingAdj G X c₁ c₂ u v) : alternatingAdj G X c₁ c₂ v u := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

/-- The two-colour component containing `u`, represented as a finite set. -/
noncomputable def flipSet (G : SimpleGraph V) (X : V → C) (u : V) (c : C) : Finset V :=
  Finset.univ.filter fun w =>
    Relation.ReflTransGen (alternatingAdj G X (X u) c) u w

@[simp]
lemma mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} {w : V} :
    w ∈ flipSet G X u c ↔
      Relation.ReflTransGen (alternatingAdj G X (X u) c) u w := by
  simp only [flipSet, mem_filter, mem_univ, true_and]

@[simp]
lemma self_mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    u ∈ flipSet G X u c :=
  mem_flipSet.mpr Relation.ReflTransGen.refl

lemma flipSet_nonempty {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    (flipSet G X u c).Nonempty := ⟨u, self_mem_flipSet⟩

lemma flipSet_card_pos {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    0 < (flipSet G X u c).card :=
  Finset.card_pos.mpr flipSet_nonempty

/-- Every vertex of a two-colour component has one of its two colours. -/
lemma colour_eq_of_mem_flipSet {G : SimpleGraph V} {X : V → C} {u : V} {c : C} {w : V}
    (hw : w ∈ flipSet G X u c) : X w = X u ∨ X w = c := by
  rw [mem_flipSet] at hw
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hstep _ =>
      rcases hstep.2 with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2

/-- Swap `c₁` and `c₂` on `S`, leaving all other vertices unchanged. -/
noncomputable def flipConfiguration (X : V → C) (S : Finset V) (c₁ c₂ : C) : V → C :=
  fun w => if w ∈ S then if X w = c₁ then c₂ else c₁ else X w

@[simp]
lemma flipConfiguration_of_mem {X : V → C} {S : Finset V} {c₁ c₂ : C} {w : V}
    (hw : w ∈ S) :
    flipConfiguration X S c₁ c₂ w = if X w = c₁ then c₂ else c₁ := by
  simp only [flipConfiguration, hw, ↓reduceIte]

@[simp]
lemma flipConfiguration_of_not_mem {X : V → C} {S : Finset V} {c₁ c₂ : C} {w : V}
    (hw : w ∉ S) : flipConfiguration X S c₁ c₂ w = X w := by
  simp only [flipConfiguration, hw, ↓reduceIte]

lemma flipConfiguration_ne_iff {G : SimpleGraph V} {X : V → C} {u : V} {c : C}
    (hc : c ≠ X u) (w : V) :
    flipConfiguration X (flipSet G X u c) (X u) c w ≠ X w ↔
      w ∈ flipSet G X u c := by
  constructor
  · intro hne
    by_contra hw
    exact hne (flipConfiguration_of_not_mem hw)
  · intro hw
    rw [flipConfiguration_of_mem hw]
    by_cases h : X w = X u
    · simp only [h, ↓reduceIte, ne_eq, hc, not_false_eq_true]
    · rcases colour_eq_of_mem_flipSet hw with h' | h'
      · exact absurd h' h
      · rw [if_neg h, h']
        exact Ne.symm hc

/-- Every graph neighbour just outside a two-colour component avoids both
component colours. -/
lemma proper_boundary_colour {F : HardListInstance V C} {X : V → C}
    (hX : F.IsProper X) {u : V} {c : C} {w z : V}
    (hw : w ∈ flipSet F.graph X u c) (hz : z ∉ flipSet F.graph X u c)
    (hadj : F.graph.Adj w z) : X z ≠ X u ∧ X z ≠ c := by
  constructor
  · intro hzu
    apply hz
    rw [mem_flipSet]
    refine (mem_flipSet.mp hw).tail ⟨hadj, ?_⟩
    rcases colour_eq_of_mem_flipSet hw with h | h
    · exact absurd (h.trans hzu.symm) (hX.1 w z hadj)
    · exact Or.inr ⟨h, hzu⟩
  · intro hzc
    apply hz
    rw [mem_flipSet]
    refine (mem_flipSet.mp hw).tail ⟨hadj, ?_⟩
    rcases colour_eq_of_mem_flipSet hw with h | h
    · exact Or.inl ⟨h, hzc⟩
    · exact absurd (h.trans hzc.symm) (hX.1 w z hadj)

/-- Whether the proposed component swap respects all lists. -/
def flipAllowed (F : HardListInstance V C) (S : Finset V) (Y : V → C) : Prop :=
  ∀ w ∈ S, Y w ∈ F.list w

/-- An allowed component swap preserves proper list-colourings. -/
lemma flip_preserves_proper {F : HardListInstance V C} {X : V → C}
    (hX : F.IsProper X) {u : V} {c : C} (hc : c ≠ X u)
    (hAllowed : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    F.IsProper (flipConfiguration X (flipSet F.graph X u c) (X u) c) := by
  constructor
  · intro w z hadj
    by_cases hw : w ∈ flipSet F.graph X u c <;>
      by_cases hz : z ∈ flipSet F.graph X u c
    · rw [flipConfiguration_of_mem hw, flipConfiguration_of_mem hz]
      have hne := hX.1 w z hadj
      rcases colour_eq_of_mem_flipSet hw with h1 | h1 <;>
        rcases colour_eq_of_mem_flipSet hz with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [if_pos h1, if_neg (fun hh => hc (h2.symm.trans hh))]
        exact hc
      · rw [if_neg (fun hh => hc (h1.symm.trans hh)), if_pos h2]
        exact fun hh => hc hh.symm
      · exact absurd (h1.trans h2.symm) hne
    · rw [flipConfiguration_of_mem hw, flipConfiguration_of_not_mem hz]
      obtain ⟨hz1, hz2⟩ := proper_boundary_colour hX hw hz hadj
      split
      · exact fun hh => hz2 hh.symm
      · exact fun hh => hz1 hh.symm
    · rw [flipConfiguration_of_not_mem hw, flipConfiguration_of_mem hz]
      obtain ⟨hz1, hz2⟩ := proper_boundary_colour hX hz hw hadj.symm
      split
      · exact hz2
      · exact hz1
    · rw [flipConfiguration_of_not_mem hw, flipConfiguration_of_not_mem hz]
      exact hX.1 w z hadj
  · intro w
    by_cases hw : w ∈ flipSet F.graph X u c
    · exact hAllowed w hw
    · rw [flipConfiguration_of_not_mem hw]
      exact hX.2 w

@[simp]
lemma flipConfiguration_at_start {G : SimpleGraph V} {X : V → C} {u : V} {c : C} :
    flipConfiguration X (flipSet G X u c) (X u) c u = c := by
  rw [flipConfiguration_of_mem self_mem_flipSet, if_pos rfl]

/-! ## The Vigoda profile and hard transition -/

/-- Aggregated accepted-flip masses in the classical Vigoda profile. -/
noncomputable def vigodaMass : ℕ → ℝ
  | 1 => 1
  | 2 => 13 / 42
  | 3 => 1 / 6
  | 4 => 2 / 21
  | 5 => 1 / 21
  | 6 => 1 / 84
  | _ => 0

lemma vigodaMass_nonneg (r : ℕ) : 0 ≤ vigodaMass r := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [vigodaMass, Std.le_refl]

lemma vigodaMass_le_one (r : ℕ) : vigodaMass r ≤ 1 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [vigodaMass, zero_le_one]

/-- The root-changing size charge used in the reserved-holding coupling. -/
lemma vigoda_central_bound (r : ℕ) :
    ((r : ℝ) - 2) * vigodaMass r ≤ 4 / 21 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [Nat.cast_add, Nat.cast_ofNat, vigodaMass, mul_zero, ge_iff_le]; norm_num

/-- Every one-sided component move has size-times-mass at most one. -/
lemma vigoda_branch_bound (r : ℕ) : (r : ℝ) * vigodaMass r ≤ 1 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [Nat.cast_add, Nat.cast_ofNat, vigodaMass, mul_zero, zero_le_one]

lemma vigoda_size_minus_one_bound (r : ℕ) :
    ((r : ℝ) - 1) * vigodaMass r ≤ 1 / 3 := by
  match r with
  | 0 => norm_num [vigodaMass]
  | 1 => norm_num [vigodaMass]
  | 2 => norm_num [vigodaMass]
  | 3 => norm_num [vigodaMass]
  | 4 => norm_num [vigodaMass]
  | 5 => norm_num [vigodaMass]
  | 6 => norm_num [vigodaMass]
  | _ + 7 => simp only [Nat.cast_add, Nat.cast_ofNat, vigodaMass, mul_zero, one_div, inv_nonneg,
      Nat.ofNat_nonneg]

/-- The port-pair box inequality from the paper, proved for all admissible
real residual masses rather than only for the finite corners. -/
lemma vigoda_port_box_bound (j r k s : ℕ)
    (hj : 1 ≤ j) (hjr : j ≤ r) (hk : 1 ≤ k) (hks : k ≤ s)
    (alpha beta : ℝ)
    (ha0 : 0 ≤ alpha) (har : alpha ≤ vigodaMass r)
    (hb0 : 0 ≤ beta) (hbs : beta ≤ vigodaMass s) :
    ((r : ℝ) / j) * alpha + ((s : ℝ) / k) * beta -
        min (alpha / j) (beta / k) ≤ 4 / 3 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hj.trans hjr
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hk.trans hks
  have hrm1 : 0 ≤ (r : ℝ) - 1 := by linarith
  have hsm1 : 0 ≤ (s : ℝ) - 1 := by linarith
  have hcentralR := vigoda_size_minus_one_bound r
  have hcentralS := vigoda_size_minus_one_bound s
  have hbranchR := vigoda_branch_bound r
  have hbranchS := vigoda_branch_bound s
  rcases le_total (alpha / j) (beta / k) with hmin | hmin
  · rw [min_eq_left hmin]
    have heq :
        (r : ℝ) / j * alpha + (s : ℝ) / k * beta - alpha / j =
          ((r : ℝ) - 1) / j * alpha + (s : ℝ) / k * beta := by ring
    rw [heq]
    have hleft : ((r : ℝ) - 1) / j * alpha ≤
        ((r : ℝ) - 1) * vigodaMass r :=
      calc
        ((r : ℝ) - 1) / j * alpha ≤ ((r : ℝ) - 1) * alpha :=
          mul_le_mul_of_nonneg_right (div_le_self hrm1 hj1) ha0
        _ ≤ ((r : ℝ) - 1) * vigodaMass r :=
          mul_le_mul_of_nonneg_left har hrm1
    have hright : (s : ℝ) / k * beta ≤ (s : ℝ) * vigodaMass s :=
      calc
        (s : ℝ) / k * beta ≤ (s : ℝ) * beta :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hk1) hb0
        _ ≤ (s : ℝ) * vigodaMass s :=
          mul_le_mul_of_nonneg_left hbs (by positivity)
    linarith
  · rw [min_eq_right hmin]
    have heq :
        (r : ℝ) / j * alpha + (s : ℝ) / k * beta - beta / k =
          (r : ℝ) / j * alpha + ((s : ℝ) - 1) / k * beta := by ring
    rw [heq]
    have hleft : (r : ℝ) / j * alpha ≤ (r : ℝ) * vigodaMass r :=
      calc
        (r : ℝ) / j * alpha ≤ (r : ℝ) * alpha :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) hj1) ha0
        _ ≤ (r : ℝ) * vigodaMass r :=
          mul_le_mul_of_nonneg_left har (by positivity)
    have hright : ((s : ℝ) - 1) / k * beta ≤
        ((s : ℝ) - 1) * vigodaMass s :=
      calc
        ((s : ℝ) - 1) / k * beta ≤ ((s : ℝ) - 1) * beta :=
          mul_le_mul_of_nonneg_right (div_le_self hsm1 hk1) hb0
        _ ≤ ((s : ℝ) - 1) * vigodaMass s :=
          mul_le_mul_of_nonneg_left hbs hsm1
    linarith

/-- A two-point distribution, used for accept/reject proposals. -/
def twoPoint {S : Type*} [Fintype S] [DecidableEq S]
    (accepted rejected : S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist S where
  w := fun s => (if s = accepted then p else 0) +
    (if s = rejected then 1 - p else 0)
  nonneg := fun s => add_nonneg (by split <;> linarith) (by split <;> linarith)
  sum_one := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

@[simp]
lemma twoPoint_w {S : Type*} [Fintype S] [DecidableEq S]
    (accepted rejected : S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : S) :
    (twoPoint accepted rejected p hp0 hp1).w s =
      (if s = accepted then p else 0) + (if s = rejected then 1 - p else 0) := rfl

/-- Acceptance probability for a nontrivial proposal. -/
noncomputable def acceptanceProbability (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : ℝ :=
  if flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c) then
    vigodaMass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card
  else 0

lemma acceptanceProbability_nonneg (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : 0 ≤ acceptanceProbability F X u c := by
  unfold acceptanceProbability
  split
  · exact div_nonneg (vigodaMass_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

lemma acceptanceProbability_le_one (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : acceptanceProbability F X u c ≤ 1 := by
  unfold acceptanceProbability
  split
  · have hcard : (1 : ℝ) ≤ (flipSet F.graph X u c).card := by
      exact_mod_cast flipSet_card_pos (G := F.graph) (X := X) (u := u) (c := c)
    rw [div_le_one (by positivity)]
    exact (vigodaMass_le_one _).trans hcard
  · exact zero_le_one

/-- Outcome law for one proposal `(u,c)`. -/
noncomputable def proposalDistribution (F : HardListInstance V C)
    (X : V → C) (u : V) (c : C) : FinDist (V → C) :=
  if c = X u then FinDist.pure X
  else twoPoint (flipConfiguration X (flipSet F.graph X u c) (X u) c) X
    (acceptanceProbability F X u c)
    (acceptanceProbability_nonneg F X u c)
    (acceptanceProbability_le_one F X u c)

/-- One hard Vigoda step. -/
noncomputable def hardStep [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) : FinDist (V → C) :=
  (FinDist.uniform (V × C)).bind fun p => proposalDistribution F X p.1 p.2

/-! ## Reversibility and stationarity of the hard transition -/

/-- A proposal with the wrong target colour at the proposal vertex cannot
move `X` to a distinct colouring `Y`. -/
lemma proposalDistribution_eq_zero {F : HardListInstance V C} {X Y : V → C}
    (hXY : X ≠ Y) (u : V) (c : C) (hc : c ≠ Y u) :
    (proposalDistribution F X u c).w Y = 0 := by
  unfold proposalDistribution
  split
  · simp only [FinDist.pure, Ne.symm hXY, ↓reduceIte]
  · rw [twoPoint_w]
    simp only [if_neg (show Y ≠ X from fun h => hXY h.symm), add_zero]
    rw [if_neg]
    intro hYflip
    apply hc
    have hroot := flipConfiguration_at_start
      (G := F.graph) (X := X) (u := u) (c := c)
    rw [← hYflip] at hroot
    exact hroot.symm

lemma hardStep_w [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X Y : V → C) :
    (hardStep F X).w Y = ∑ p : V × C,
      ((Fintype.card (V × C) : ℝ))⁻¹ *
        (proposalDistribution F X p.1 p.2).w Y := rfl

/-- Starting from a proper colouring, the hard transition stays in the
proper fibre. -/
lemma hardStep_support [Nonempty V] [Nonempty C]
    {F : HardListInstance V C} {X Y : V → C}
    (hX : F.IsProper X) (hY : ¬F.IsProper Y) : (hardStep F X).w Y = 0 := by
  rw [hardStep_w]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mul_eq_zero]
  right
  obtain ⟨u, c⟩ := p
  have hXY : X ≠ Y := fun h => hY (h ▸ hX)
  unfold proposalDistribution
  split
  · simp only [FinDist.pure, Ne.symm hXY, ↓reduceIte]
  · rename_i hcx
    rw [twoPoint_w]
    simp only [if_neg (show Y ≠ X from fun h => hXY h.symm), add_zero]
    by_cases hYflip :
        Y = flipConfiguration X (flipSet F.graph X u c) (X u) c
    · rw [if_pos hYflip]
      unfold acceptanceProbability
      rw [if_neg]
      intro hAllowed
      exact hY (hYflip ▸ flip_preserves_proper hX hcx hAllowed)
    · rw [if_neg hYflip]

/-! ## The concrete list instance selected by an active set -/

/-! ## The exact root-local interface consumed by the allocation proof -/

/-- Two active hard instances generated from adjacent configurations agree
away from their unique disagreement vertex.  The extra two fields record the
regular-colour incident-edge agreement and the fact that one-sided root list
deletions can involve only the two root colours. -/
structure RootLocalPair (FX FY : HardListInstance V C)
    (X Y : V → C) (v : V) (a b : C) : Prop where
  X_root : X v = a
  Y_root : Y v = b
  colours_ne : a ≠ b
  agree_off_root : ∀ u, u ≠ v → X u = Y u
  properX : FX.IsProper X
  properY : FY.IsProper Y
  offRoot_edge_iff : ∀ u w, u ≠ v → w ≠ v →
    (FX.graph.Adj u w ↔ FY.graph.Adj u w)
  offRoot_list_eq : ∀ u, u ≠ v → FX.list u = FY.list u
  regular_root_edge_iff : ∀ u c, u ≠ v → X u = c → c ≠ a → c ≠ b →
    (FX.graph.Adj v u ↔ FY.graph.Adj v u)
  root_list_regular_iff : ∀ c, c ≠ a → c ≠ b →
    (c ∈ FX.list v ↔ c ∈ FY.list v)

/-- For a regular colour, alternating adjacency agrees away from the root. -/
lemma RootLocalPair.alternatingAdj_iff_off_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c₁ c₂ : C}
    (h : RootLocalPair FX FY X Y v a b)
    {u w : V} (hu : u ≠ v) (hw : w ≠ v) :
    alternatingAdj FX.graph X c₁ c₂ u w ↔ alternatingAdj FY.graph Y c₁ c₂ u w := by
  unfold alternatingAdj
  rw [h.offRoot_edge_iff u w hu hw, h.agree_off_root u hu, h.agree_off_root w hw]

/-- Alternating adjacency in the graph with the root removed. -/
def offRootAlternatingAdj (F : HardListInstance V C) (X : V → C)
    (v : V) (c₁ c₂ : C) (u w : V) : Prop :=
  u ≠ v ∧ w ≠ v ∧ alternatingAdj F.graph X c₁ c₂ u w

/-- A two-colour component computed after deleting the root. -/
noncomputable def offRootComponent (F : HardListInstance V C) (X : V → C)
    (v : V) (c₁ c₂ : C) (u : V) : Finset V :=
  Finset.univ.filter fun w =>
    Relation.ReflTransGen (offRootAlternatingAdj F X v c₁ c₂) u w

/-- The two active instances have exactly the same two-colour components after
the root is deleted. -/
lemma RootLocalPair.offRootComponent_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c₁ c₂ : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) :
    offRootComponent FX X v c₁ c₂ u = offRootComponent FY Y v c₁ c₂ u := by
  have hrel : offRootAlternatingAdj FX X v c₁ c₂ =
      offRootAlternatingAdj FY Y v c₁ c₂ := by
    funext w z
    apply propext
    unfold offRootAlternatingAdj
    constructor
    · rintro ⟨hw, hz, hstep⟩
      exact ⟨hw, hz, (h.alternatingAdj_iff_off_root hw hz).mp hstep⟩
    · rintro ⟨hw, hz, hstep⟩
      exact ⟨hw, hz, (h.alternatingAdj_iff_off_root hw hz).mpr hstep⟩
  unfold offRootComponent
  rw [hrel]

/-! ## Coupled activations from common Bernoulli bits -/

/-! ## Hamming estimates for partial-coupling completion -/

end Vigoda
end PottsCI

end -- module ZeroFreeness.Coupling.Vigoda.ComponentCoupling

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardFlipBoundary =====
section

/-!
# One-colour list deletion for the concrete hard Vigoda kernel

All kernels in this module are the actual component-flip kernels.  A list
colour deletion can reject only the two-colour component containing its
vertex.  The proof below uses this geometry, rather than assuming a row
transport estimate.
-/

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

lemma alternating_reachable_reverse {G : SimpleGraph V} {X : V → C} {a b : C}
    {u v : V} (h : Relation.ReflTransGen (alternatingAdj G X a b) u v) :
    Relation.ReflTransGen (alternatingAdj G X a b) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (alternatingAdj_symm hstep)).trans ih

lemma proposal_pair_of_changes_root {G : SimpleGraph V} {X : V → C}
    {u r : V} {c a : C} (hra : X r ≠ a)
    (hchange : flipConfiguration X (flipSet G X u c) (X u) c r = a) :
    (X u = X r ∧ c = a) ∨ (X u = a ∧ c = X r) := by
  have hr : r ∈ flipSet G X u c := by
    by_contra hn
    rw [flipConfiguration_of_not_mem hn] at hchange
    exact hra hchange
  rw [flipConfiguration_of_mem hr] at hchange
  by_cases h : X r = X u
  · rw [if_pos h] at hchange
    exact Or.inl ⟨h.symm, hchange⟩
  · rw [if_neg h] at hchange
    rcases colour_eq_of_mem_flipSet hr with h' | h'
    · exact (h h').elim
    · exact Or.inr ⟨hchange, h'.symm⟩

lemma flipSet_eq_of_changes_root {G : SimpleGraph V} {X : V → C}
    {u r : V} {c a : C} (hra : X r ≠ a)
    (hchange : flipConfiguration X (flipSet G X u c) (X u) c r = a) :
    flipSet G X u c = flipSet G X r a := by
  have hr : r ∈ flipSet G X u c := by
    by_contra hn
    rw [flipConfiguration_of_not_mem hn] at hchange
    exact hra hchange
  have hp := proposal_pair_of_changes_root hra hchange
  have hrel : alternatingAdj G X (X u) c = alternatingAdj G X (X r) a := by
    funext w z
    apply propext
    rcases hp with ⟨hu, hc⟩ | ⟨hu, hc⟩
    · rw [hu, hc]
    · rw [hu, hc]
      exact alternatingAdj_comm_colours
  have hur := mem_flipSet.mp hr
  rw [hrel] at hur
  ext w
  rw [mem_flipSet, mem_flipSet, hrel]
  exact ⟨fun h => (alternating_reachable_reverse hur).trans h, fun h => hur.trans h⟩

lemma ham_flip_eq_card {G : SimpleGraph V} {X : V → C} {u : V} {c : C}
    (hc : c ≠ X u) :
    ham (flipConfiguration X (flipSet G X u c) (X u) c) X =
      ((flipSet G X u c).card : ℝ) := by
  unfold ham hamCard
  congr 1
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipConfiguration_ne_iff hc]

end PottsCI.Vigoda

end -- module ZeroFreeness.Coupling.Vigoda.HardFlipBoundary

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardMoveMass =====
section

/-! The exact mass of one feasible component move in the concrete hard kernel. -/

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

lemma flipConfiguration_swap_colours {X : V → C} {S : Finset V} {a b : C}
    (hab : a ≠ b) (hcol : ∀ w ∈ S, X w = a ∨ X w = b) :
    flipConfiguration X S a b = flipConfiguration X S b a := by
  funext w
  by_cases hw : w ∈ S
  · rw [flipConfiguration_of_mem hw, flipConfiguration_of_mem hw]
    rcases hcol w hw with ha | hb
    · simp only [ha, ↓reduceIte, hab]
    · simp only [hb, hab.symm, ↓reduceIte]
  · simp only [flipConfiguration_of_not_mem hw]

/-- Proposing the new colour at any vertex in a component describes the
same component move, regardless of which colour it initially carries. -/
lemma component_move_from_member (G : SimpleGraph V) (X : V → C) (u : V) (c : C)
    (hc : c ≠ X u) (v : V) (hv : v ∈ flipSet G X u c) :
    let Y := flipConfiguration X (flipSet G X u c) (X u) c
    flipSet G X v (Y v) = flipSet G X u c ∧
      flipConfiguration X (flipSet G X v (Y v)) (X v) (Y v) = Y := by
  dsimp only
  let Y := flipConfiguration X (flipSet G X u c) (X u) c
  change flipSet G X v (Y v) = flipSet G X u c ∧
    flipConfiguration X (flipSet G X v (Y v)) (X v) (Y v) = Y
  have hne : X v ≠ Y v := ((flipConfiguration_ne_iff hc v).mpr hv).symm
  have hset : flipSet G X v (Y v) = flipSet G X u c :=
    (flipSet_eq_of_changes_root hne (show Y v = Y v from rfl)).symm
  refine ⟨hset, ?_⟩
  rw [hset]
  rcases proposal_pair_of_changes_root hne (show Y v = Y v from rfl) with
    ⟨hu, hy⟩ | ⟨hu, hy⟩
  · rw [← hu, ← hy]
  · rw [← hu, ← hy]
    exact (flipConfiguration_swap_colours hc.symm
      (fun w hw => colour_eq_of_mem_flipSet hw)).symm

lemma proposal_mass_of_component_member (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c))
    (v : V) (hv : v ∈ flipSet F.graph X u c) :
    let Y := flipConfiguration X (flipSet F.graph X u c) (X u) c
    (proposalDistribution F X v (Y v)).w Y =
      vigodaMass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card := by
  let Y := flipConfiguration X (flipSet F.graph X u c) (X u) c
  change (proposalDistribution F X v (Y v)).w Y = _
  have hne : Y v ≠ X v := (flipConfiguration_ne_iff hc v).mpr hv
  have hYX : Y ≠ X := fun h => hne (congrFun h v)
  obtain ⟨hset, hconf⟩ := component_move_from_member F.graph X u c hc v hv
  change flipSet F.graph X v (Y v) = flipSet F.graph X u c at hset
  change flipConfiguration X (flipSet F.graph X v (Y v)) (X v) (Y v) = Y at hconf
  have hprob : acceptanceProbability F X v (Y v) =
      vigodaMass (flipSet F.graph X u c).card / (flipSet F.graph X u c).card := by
    unfold acceptanceProbability
    rw [hconf, hset, if_pos ha]
  unfold proposalDistribution
  rw [if_neg hne, twoPoint_w, hprob, hconf]
  simp only [↓reduceIte, hYX, add_zero]

/-- Exactly one colour proposal per vertex of a component produces this
move; hence its total transition mass is `p_s/(|V| q)`. -/
theorem hardStep_component_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) =
      vigodaMass (flipSet F.graph X u c).card /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  let S := flipSet F.graph X u c
  let Y := flipConfiguration X S (X u) c
  let mass := vigodaMass S.card / (S.card : ℝ)
  let k := (Fintype.card (V × C) : ℝ)⁻¹
  have hYX : Y ≠ X := by
    intro h
    have hn := (flipConfiguration_ne_iff (G := F.graph) hc u).mpr self_mem_flipSet
    exact hn (congrFun h u)
  have hinner (v : V) : (∑ d : C, k * (proposalDistribution F X v d).w Y) =
      if v ∈ S then k * mass else 0 := by
    rw [Finset.sum_eq_single (Y v)]
    · by_cases hv : v ∈ S
      · rw [if_pos hv, proposal_mass_of_component_member F X u c hc ha v hv]
      · have hyv : Y v = X v := flipConfiguration_of_not_mem hv
        rw [if_neg hv, hyv]
        simp only [proposalDistribution, ↓reduceIte, FinDist.pure, hYX, mul_zero]
    · intro d _ hd
      rw [proposalDistribution_eq_zero hYX.symm v d hd, mul_zero]
    · simp only [mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]
  change (hardStep F X).w Y = _
  rw [hardStep_w, Fintype.sum_prod_type]
  change (∑ v : V, ∑ d : C, k * (proposalDistribution F X v d).w Y) = _
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (flipSet_card_pos (G := F.graph)
    (X := X) (u := u) (c := c)).ne'
  dsimp [k, mass]
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp
  rfl

/-- The proposals that retain their current colour reserve holding mass
`1/q`; this pays for the root-colour moves paired with holding. -/
theorem hardStep_holding_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) :
    1 / (Fintype.card C : ℝ) ≤ (hardStep F X).w X := by
  let k := (Fintype.card (V × C) : ℝ)⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsingle (u : V) : k ≤ ∑ c : C, k * (proposalDistribution F X u c).w X := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun c => k * (proposalDistribution F X u c).w X)
      (fun c _ => mul_nonneg hk ((proposalDistribution F X u c).nonneg X))
      (Finset.mem_univ (X u))
    simpa only [proposalDistribution, FinDist.pure, ge_iff_le, ↓reduceIte, mul_one] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hsingle u)
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := V)
  have hid : (∑ _u : V, k) = 1 / (Fintype.card C : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, k,
      Fintype.card_prod, Nat.cast_mul]
    field_simp
  rw [hid] at hsum
  rw [hardStep_w, Fintype.sum_prod_type]
  exact hsum

end
end PottsCI.Vigoda

end -- module ZeroFreeness.Coupling.Vigoda.HardMoveMass

-- ===== transplanted module ZeroFreeness.Coupling.Foundations.PartialCoupling =====
section

/-! Completion of finite partial couplings. Adapted from the earlier project's
CarlsonVigoda/ComponentCoupling.lean; independent of the flip profile. -/

namespace ZeroFreeness
open Finset PottsCI
noncomputable section
variable {S T : Type*} [Fintype S] [Fintype T]

/-- A nonnegative partial matching whose row and column masses do not exceed
the desired marginals. -/
structure PartialCoupling (mu : FinDist S) (nu : FinDist T) where
  w : S -> T -> ℝ
  nonneg : forall x y, 0 <= w x y
  row_le : forall x, (∑ y, w x y) <= mu.w x
  col_le : forall y, (∑ x, w x y) <= nu.w y

namespace PartialCoupling

variable {mu : FinDist S} {nu : FinDist T}

def mass (kappa : PartialCoupling mu nu) : ℝ :=
  ∑ x, ∑ y, kappa.w x y

def leftResidual (kappa : PartialCoupling mu nu) (x : S) : ℝ :=
  mu.w x - ∑ y, kappa.w x y

def rightResidual (kappa : PartialCoupling mu nu) (y : T) : ℝ :=
  nu.w y - ∑ x, kappa.w x y

lemma leftResidual_nonneg (kappa : PartialCoupling mu nu) (x : S) :
    0 <= kappa.leftResidual x := by
  exact sub_nonneg.mpr (kappa.row_le x)

lemma rightResidual_nonneg (kappa : PartialCoupling mu nu) (y : T) :
    0 <= kappa.rightResidual y := by
  exact sub_nonneg.mpr (kappa.col_le y)

lemma sum_leftResidual (kappa : PartialCoupling mu nu) :
    (∑ x, kappa.leftResidual x) = 1 - kappa.mass := by
  simp only [leftResidual, sum_sub_distrib, mu.sum_one, mass]

lemma sum_rightResidual (kappa : PartialCoupling mu nu) :
    (∑ y, kappa.rightResidual y) = 1 - kappa.mass := by
  simp only [rightResidual, sum_sub_distrib, nu.sum_one, mass]
  rw [sum_comm]

lemma residualTotal_nonneg (kappa : PartialCoupling mu nu) :
    0 <= 1 - kappa.mass := by
  rw [← kappa.sum_leftResidual]
  exact sum_nonneg fun x _ => kappa.leftResidual_nonneg x

private lemma leftResidual_eq_zero_of_total (kappa : PartialCoupling mu nu)
    (hzero : 1 - kappa.mass = 0) (x : S) : kappa.leftResidual x = 0 := by
  apply le_antisymm
  · have hsum : (∑ z, kappa.leftResidual z) = 0 := by
      rw [kappa.sum_leftResidual, hzero]
    exact (sum_eq_zero_iff_of_nonneg
      (fun z _ => kappa.leftResidual_nonneg z)).mp hsum x (mem_univ x) |>.le
  · exact kappa.leftResidual_nonneg x

private lemma rightResidual_eq_zero_of_total (kappa : PartialCoupling mu nu)
    (hzero : 1 - kappa.mass = 0) (y : T) : kappa.rightResidual y = 0 := by
  apply le_antisymm
  · have hsum : (∑ z, kappa.rightResidual z) = 0 := by
      rw [kappa.sum_rightResidual, hzero]
    exact (sum_eq_zero_iff_of_nonneg
      (fun z _ => kappa.rightResidual_nonneg z)).mp hsum y (mem_univ y) |>.le
  · exact kappa.rightResidual_nonneg y

/-- Complete the unmatched residual mass by its normalized product.  The
formula also covers zero residual mass: then all residual coordinates vanish.
-/
def complete (kappa : PartialCoupling mu nu) : FinDist.Coupling mu nu where
  w := fun x y => kappa.w x y +
    kappa.leftResidual x * kappa.rightResidual y / (1 - kappa.mass)
  nonneg := fun x y => add_nonneg (kappa.nonneg x y)
    (div_nonneg (mul_nonneg (kappa.leftResidual_nonneg x)
      (kappa.rightResidual_nonneg y)) kappa.residualTotal_nonneg)
  sum_row := fun x => by
    rw [sum_add_distrib]
    by_cases hzero : 1 - kappa.mass = 0
    · have hx := kappa.leftResidual_eq_zero_of_total hzero x
      rw [hzero]
      simp only [div_zero]
      simp only [sum_const_zero, add_zero]
      simp only [leftResidual] at hx
      linarith
    · calc
        (∑ y, kappa.w x y) +
              (∑ y, kappa.leftResidual x * kappa.rightResidual y /
                (1 - kappa.mass))
            = (∑ y, kappa.w x y) + kappa.leftResidual x := by
                rw [← sum_div, ← mul_sum, kappa.sum_rightResidual,
                  mul_div_assoc, div_self hzero, mul_one]
        _ = mu.w x := by simp only [leftResidual]; ring
  sum_col := fun y => by
    rw [sum_add_distrib]
    by_cases hzero : 1 - kappa.mass = 0
    · have hy := kappa.rightResidual_eq_zero_of_total hzero y
      rw [hzero]
      simp only [div_zero]
      simp only [sum_const_zero, add_zero]
      simp only [rightResidual] at hy
      linarith
    · calc
        (∑ x, kappa.w x y) +
              (∑ x, kappa.leftResidual x * kappa.rightResidual y /
                (1 - kappa.mass))
            = (∑ x, kappa.w x y) + kappa.rightResidual y := by
                rw [← sum_div, ← sum_mul, kappa.sum_leftResidual]
                rw [mul_comm, mul_div_assoc, div_self hzero, mul_one]
        _ = nu.w y := by simp only [rightResidual]; ring

def cost (kappa : PartialCoupling mu nu) (d : S -> T -> ℝ) : ℝ :=
  ∑ x, ∑ y, kappa.w x y * d x y

/-- Completing residual masses preserves separate charges on each side.
This is the bound used when residual component moves are paired across
different colour groups. The cost itself may be a signed Hamming drift. -/
theorem complete_cost_le_separable (kappa : PartialCoupling mu nu)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ)
    (hd : ∀ x y, d x y ≤ a x + b y) :
    kappa.complete.cost d ≤ kappa.cost d +
      (∑ x, kappa.leftResidual x * a x) +
      (∑ y, kappa.rightResidual y * b y) := by
  let R (x : S) (y : T) :=
    kappa.leftResidual x * kappa.rightResidual y / (1 - kappa.mass)
  have hR (x : S) (y : T) : 0 ≤ R x y :=
    div_nonneg (mul_nonneg (kappa.leftResidual_nonneg x)
      (kappa.rightResidual_nonneg y)) kappa.residualTotal_nonneg
  have hrow (x : S) : ∑ y, R x y = kappa.leftResidual x := by
    have h := kappa.complete.sum_row x
    change (∑ y, (kappa.w x y + R x y)) = mu.w x at h
    rw [sum_add_distrib] at h
    unfold leftResidual
    linarith
  have hcol (y : T) : ∑ x, R x y = kappa.rightResidual y := by
    have h := kappa.complete.sum_col y
    change (∑ x, (kappa.w x y + R x y)) = nu.w y at h
    rw [sum_add_distrib] at h
    unfold rightResidual
    linarith
  have ha : (∑ x, ∑ y, R x y * a x) = ∑ x, kappa.leftResidual x * a x := by
    simp_rw [← sum_mul, hrow]
  have hb : (∑ x, ∑ y, R x y * b y) = ∑ y, kappa.rightResidual y * b y := by
    rw [sum_comm]
    simp_rw [← sum_mul, hcol]
  have hbound : (∑ x, ∑ y, R x y * d x y) ≤
      (∑ x, kappa.leftResidual x * a x) + (∑ y, kappa.rightResidual y * b y) := by
    calc
      _ ≤ ∑ x, ∑ y, R x y * (a x + b y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hd x y) (hR x y)
      _ = _ := by simp_rw [mul_add, sum_add_distrib]; rw [ha, hb]
  have hsplit : kappa.complete.cost d = kappa.cost d + ∑ x, ∑ y, R x y * d x y := by
    simp only [FinDist.Coupling.cost, complete, PartialCoupling.cost, R, add_mul,
      sum_add_distrib]
  rw [hsplit]
  linarith

end PartialCoupling
end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Foundations.PartialCoupling

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.VigodaArithmetic =====
section

/-!
# Exact local arithmetic for the strict Vigoda coupling

This module proves local profile and charge inequalities from the actual
Vigoda profile. The two-neighbour certificate is checked by Lean's kernel
after a proved size truncation; it does not trust a Python run or add an assumption.
The graph-to-charge coupling construction is a separate theorem.
-/

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

lemma profile_zero_of_seven_le (r : ℕ) (hr : 7 ≤ r) : vigodaMass r = 0 := by
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | _ + 7 => simp only [vigodaMass]

lemma profile_large_component_bound (r : ℕ) (hr : 3 ≤ r) :
    (r : ℝ) * vigodaMass r ≤ 1 / 2 := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [vigodaMass] at *
  · rw [profile_zero_of_seven_le r (by omega)]
    norm_num

/-- The residual rate after matching a singleton-root extension. -/
def profileDiff (r : ℕ) : ℝ := vigodaMass r - vigodaMass (r + 1)

lemma profileDiff_nonneg (r : ℕ) (hr : 1 ≤ r) : 0 ≤ profileDiff r := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [profileDiff, vigodaMass] at *
  · have hlarge : 7 ≤ r := by omega
    simp only [profileDiff, profile_zero_of_seven_le r hlarge,
        profile_zero_of_seven_le (r + 1) (by omega), sub_self, Std.le_refl]

lemma size_mul_profileDiff_le (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * profileDiff r ≤ 29 / 42 := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [profileDiff, vigodaMass] at *
  · have hlarge : 7 ≤ r := by omega
    norm_num [profileDiff, profile_zero_of_seven_le r hlarge,
      profile_zero_of_seven_le (r + 1) (by omega)]

lemma sub_one_mul_profileDiff_le (r : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) - 1) * profileDiff r ≤ 1 / 7 := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [profileDiff, vigodaMass] at *
  · have hlarge : 7 ≤ r := by omega
    simp only [profileDiff, profile_zero_of_seven_le r hlarge,
        profile_zero_of_seven_le (r + 1) (by omega), sub_self, mul_zero, one_div, inv_nonneg,
        Nat.ofNat_nonneg]

/-- Size charges minus the guaranteed common-neighbour matching saving. -/
def pairCharge (r s : ℕ) (u w : ℝ) : ℝ := r * u + s * w - min u w

/-- The one-neighbour estimate holds throughout the residual-mass rectangle,
including blocked off-root moves. -/
theorem one_neighbour_box (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (u w : ℝ) (_hu0 : 0 ≤ u) (hur : u ≤ profileDiff r)
    (_hw0 : 0 ≤ w) (hws : w ≤ profileDiff s) : pairCharge r s u w ≤ 5 / 6 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hru : (r : ℝ) * u ≤ 29 / 42 :=
    (mul_le_mul_of_nonneg_left hur (by positivity)).trans (size_mul_profileDiff_le r hr)
  have hsw : (s : ℝ) * w ≤ 29 / 42 :=
    (mul_le_mul_of_nonneg_left hws (by positivity)).trans (size_mul_profileDiff_le s hs)
  have hrmu : ((r : ℝ) - 1) * u ≤ 1 / 7 :=
    (mul_le_mul_of_nonneg_left hur (by linarith)).trans (sub_one_mul_profileDiff_le r hr)
  have hsmw : ((s : ℝ) - 1) * w ≤ 1 / 7 :=
    (mul_le_mul_of_nonneg_left hws (by linarith)).trans (sub_one_mul_profileDiff_le s hs)
  unfold pairCharge
  rcases le_total u w with huw | hwu
  · rw [min_eq_left huw]
    linarith
  · rw [min_eq_right hwu]
    linarith

theorem root_colour_one_neighbour_bound (s : ℕ) :
    (s : ℝ) * vigodaMass s - ((s + 1 : ℕ) : ℝ) * vigodaMass (s + 1) ≤ 8 / 21 := by
  by_cases hsmall : s ≤ 6
  · interval_cases s <;> norm_num [vigodaMass]
  · have hlarge : 7 ≤ s := by omega
    norm_num [profile_zero_of_seven_le s hlarge,
      profile_zero_of_seven_le (s + 1) (by omega)]

/-! ## Kernel-checked two-neighbour arithmetic at scale 84 -/

/-- The exact profile in integer units of `1 / 84`. -/
def scaledP : ℕ → ℤ
  | 1 => 84
  | 2 => 26
  | 3 => 14
  | 4 => 8
  | 5 => 4
  | 6 => 1
  | _ => 0

lemma scaledP_zero_of_seven_le (r : ℕ) (hr : 7 ≤ r) : scaledP r = 0 := by
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | _ + 7 => simp only [scaledP]

lemma scaledP_eq_profile (r : ℕ) : (scaledP r : ℝ) = 84 * vigodaMass r := by
  by_cases hsmall : r ≤ 6
  · interval_cases r <;> norm_num [scaledP, vigodaMass]
  · rw [scaledP_zero_of_seven_le r (by omega), profile_zero_of_seven_le r (by omega)]
    norm_num

/-- One two-component family, after its root-to-largest-component match.
The root move is feasible iff both off-root moves are feasible; the new root
colour is assumed available, as in the exceptional regular-colour case. -/
structure FamilyCharge where
  rootCost : ℤ
  firstResidual : ℤ
  secondResidual : ℤ
  firstCost : ℤ
  secondCost : ℤ

/-- The four linear forms of a family record that control the two-neighbour charge:
`K - u - w`, `K - u`, `K - w` and `K`, where `K = rootCost + firstCost + secondCost` and
`u`, `w` are the two residuals. Their maxima over all records with sizes in `[1, 7]`
are `56`, `110`, `110` and `168`. -/
def FamilyCharge.bounded (x : FamilyCharge) : Bool :=
  decide (x.rootCost + x.firstCost + x.secondCost - x.firstResidual - x.secondResidual ≤ 56) &&
    decide (x.rootCost + x.firstCost + x.secondCost - x.firstResidual ≤ 110) &&
    decide (x.rootCost + x.firstCost + x.secondCost - x.secondResidual ≤ 110) &&
    decide (x.rootCost + x.firstCost + x.secondCost ≤ 168)

/-- Two bounded family records have charge at most `224`: the charge is the largest of
`(K₁ - u₁ - w₁) + K₂`, `(K₁ - u₁) + (K₂ - w₂)`, `(K₁ - w₁) + (K₂ - u₂)` and
`K₁ + (K₂ - u₂ - w₂)`. -/
theorem FamilyCharge.pair_charge_le (a b : FamilyCharge) (ha : a.bounded = true)
    (hb : b.bounded = true) :
    a.rootCost + b.rootCost + a.firstCost + a.secondCost + b.firstCost + b.secondCost -
      min a.firstResidual b.firstResidual - min a.secondResidual b.secondResidual ≤ 224 := by
  simp only [FamilyCharge.bounded, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  omega

end

end ZeroFreeness.VigodaArithmetic

end -- module ZeroFreeness.Coupling.Vigoda.VigodaArithmetic

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.VigodaChargeFormula =====
section

/-!
# Real-valued form of the Vigoda local charge certificate

This file identifies the integer certificate with the literal root and
residual-mass formulas in the main text. It also supplies the analytic bound
when two root neighbours share an off-root component.
-/

namespace ZeroFreeness.VigodaArithmetic

open PottsCI.Vigoda

noncomputable section

lemma profile_antitone (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) :
    vigodaMass s ≤ vigodaMass r := by
  by_cases hs : 7 ≤ s
  · rw [profile_zero_of_seven_le s hs]
    exact vigodaMass_nonneg r
  · have hs6 : s ≤ 6 := by omega
    have hr6 : r ≤ 6 := by omega
    interval_cases r <;> interval_cases s <;> norm_num [vigodaMass] at *

def familyRootRate (r s : ℕ) (f g : Bool) : ℝ :=
  if f && g then vigodaMass (1 + r + s) else 0

lemma min_size_root_bound (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((min r s : ℕ) : ℝ) * vigodaMass (1 + r + s) ≤ 1 / 6 := by
  by_cases hlarge : 7 ≤ 1 + r + s
  · rw [profile_zero_of_seven_le _ hlarge]
    norm_num
  · have hrsmall : r ≤ 5 := by omega
    have hssmall : s ≤ 5 := by omega
    interval_cases r <;> interval_cases s <;> norm_num [vigodaMass] at *

theorem regular_high_multiplicity_arithmetic (m : ℕ) (hm : 3 ≤ m) :
    8 / 21 + 4 * (m : ℝ) / 3 ≤ 11 * (m : ℝ) / 6 - 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

end

end ZeroFreeness.VigodaArithmetic

end -- module ZeroFreeness.Coupling.Vigoda.VigodaChargeFormula

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.IncidenceMatching =====
section

/-!
# Incidence allocation for component couplings

Each incidence (an active neighbour of the disagreement vertex) belongs to
one component on each side. Dividing a component's residual mass by its
number of incidences gives a partial matching with no overdrawn row or column.
-/

namespace ZeroFreeness.IncidenceMatching

open scoped BigOperators
open PottsCI PottsCI.Vigoda ZeroFreeness.VigodaArithmetic

noncomputable section

variable {I A B : Type*} [Fintype I]
variable [DecidableEq A] [DecidableEq B]

def count (f : I → A) (a : A) : ℕ := (Finset.univ.filter fun i => f i = a).card

lemma count_pos (f : I → A) (i : I) : 0 < count f (f i) := by
  apply Finset.card_pos.mpr
  exact ⟨i, by simp⟩

lemma count_pos_of_surjective (f : I → A) (hf : Function.Surjective f) (a : A) :
    0 < count f a := by
  obtain ⟨i, rfl⟩ := hf a
  exact count_pos f i

lemma count_comp_equiv {J : Type*} [Fintype J] (e : I ≃ J) (f : J → A) (a : A) :
    count (fun i => f (e i)) a = count f a := by
  have hc := Fintype.card_congr (e.subtypeEquiv
    (p := fun i => f (e i) = a) (q := fun j => f j = a) (fun _ => Iff.rfl))
  simpa only [Fintype.card_subtype, count] using hc

def share (f : I → A) (r : A → ℝ) (i : I) : ℝ := r (f i) / count f (f i)

def atIncidence (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (i : I) : ℝ :=
  min (share f r i) (share g s i)

def matrix (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (a : A) (b : B) : ℝ :=
  ∑ i, if f i = a ∧ g i = b then atIncidence f g r s i else 0

lemma share_nonneg (f : I → A) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (i : I) :
    0 ≤ share f r i := div_nonneg (hr _) (Nat.cast_nonneg _)

lemma atIncidence_nonneg (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (i : I) :
    0 ≤ atIncidence f g r s i :=
  le_min (share_nonneg f r hr i) (share_nonneg g s hs i)

lemma matrix_nonneg (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b) (a : A) (b : B) :
    0 ≤ matrix f g r s a b := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact atIncidence_nonneg f g r s hr hs i
  · exact le_rfl

lemma matrix_row [Fintype B] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (a : A) :
    (∑ b, matrix f g r s a b) = ∑ i, if f i = a then atIncidence f g r s i else 0 := by
  unfold matrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = a <;> simp only [h, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      false_and, Finset.sum_const_zero]

lemma matrix_col [Fintype A] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (b : B) :
    (∑ a, matrix f g r s a b) = ∑ i, if g i = b then atIncidence f g r s i else 0 := by
  unfold matrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g i = b <;> simp only [h, and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      and_false, Finset.sum_const_zero]

lemma sum_share_fibre (f : I → A) (r : A → ℝ) (a : A) :
    (∑ i, if f i = a then share f r i else 0) =
      (count f a : ℝ) * (r a / count f a) := by
  have hterm (i : I) : (if f i = a then share f r i else 0) =
      if f i = a then r a / count f a else 0 := by
    by_cases h : f i = a <;> simp only [h, ↓reduceIte, share]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma sum_share_fibre_le (f : I → A) (r : A → ℝ) (hr : ∀ a, 0 ≤ r a) (a : A) :
    (∑ i, if f i = a then share f r i else 0) ≤ r a := by
  rw [sum_share_fibre]
  by_cases hc : count f a = 0
  · simpa only [hc, CharP.cast_eq_zero, div_zero, mul_zero] using hr a
  · have hcR : (count f a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    exact le_of_eq (by field_simp)

lemma matrix_row_le [Fintype B] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hr : ∀ a, 0 ≤ r a) (a : A) : (∑ b, matrix f g r s a b) ≤ r a := by
  rw [matrix_row]
  calc
    (∑ i, if f i = a then atIncidence f g r s i else 0) ≤
        ∑ i, if f i = a then share f r i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    _ ≤ r a := sum_share_fibre_le f r hr a

lemma matrix_col_le [Fintype A] (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ)
    (hs : ∀ b, 0 ≤ s b) (b : B) : (∑ a, matrix f g r s a b) ≤ s b := by
  rw [matrix_col]
  calc
    (∑ i, if g i = b then atIncidence f g r s i else 0) ≤
        ∑ i, if g i = b then share g s i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
    _ ≤ s b := sum_share_fibre_le g s hs b

/-- A matrix entry may collect several incidences. Its cost is exactly the
sum of the costs of those incidences, so repeated component pairs are safe. -/
lemma matrix_weighted_sum [Fintype A] [Fintype B]
    (f : I → A) (g : I → B) (r : A → ℝ) (s : B → ℝ) (d : A → B → ℝ) :
    (∑ a, ∑ b, matrix f g r s a b * d a b) =
      ∑ i, atIncidence f g r s i * d (f i) (g i) := by
  simp_rw [matrix, Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero]

/-- Every component that is indexed by the family meets an incidence.
Consequently its mass is recovered exactly from its equal shares. -/
lemma sum_share [Fintype A] (f : I → A) (hf : Function.Surjective f) (r : A → ℝ) :
    (∑ i, share f r i) = ∑ a, r a := by
  calc
    (∑ i, share f r i) = ∑ i, ∑ a,
        if f i = a then share f r i else 0 := by simp only [Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    _ = ∑ a, ∑ i, if f i = a then share f r i else 0 := Finset.sum_comm
    _ = ∑ a, r a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_share_fibre]
      have hc : (count f a : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (count_pos_of_surjective f hf a))
      field_simp

lemma sum_weighted_share [Fintype A] (f : I → A) (hf : Function.Surjective f)
    (r w : A → ℝ) : (∑ i, w (f i) * share f r i) = ∑ a, w a * r a := by
  have h := sum_share f hf (fun a => w a * r a)
  simpa only [share, mul_div_assoc] using h

/-- The remaining size charges minus the matching saving, written entirely
as a sum over actual incidences. -/
theorem charge_as_incidence_sum [Fintype A] [Fintype B] (f : I → A) (g : I → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r aSize : A → ℝ) (s bSize : B → ℝ) :
    (∑ a, aSize a * r a) + (∑ b, bSize b * s b) -
        (∑ i, atIncidence f g r s i) =
      ∑ i, (aSize (f i) * share f r i + bSize (g i) * share g s i -
        atIncidence f g r s i) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_weighted_share f hf, sum_weighted_share g hg]

/-- The `4m/3` off-root bound now follows from the actual incidence
allocation and the Vigoda profile box inequality. -/
theorem incidence_charge_le_four_thirds [Fintype A] [Fintype B] (f : I → A) (g : I → B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (r : A → ℝ) (s : B → ℝ) (aSize : A → ℕ) (bSize : B → ℕ)
    (hr : ∀ a, 0 ≤ r a) (hs : ∀ b, 0 ≤ s b)
    (hrp : ∀ a, r a ≤ vigodaMass (aSize a))
    (hsp : ∀ b, s b ≤ vigodaMass (bSize b))
    (hcardA : ∀ a, count f a ≤ aSize a) (hcardB : ∀ b, count g b ≤ bSize b) :
    (∑ a, (aSize a : ℝ) * r a) + (∑ b, (bSize b : ℝ) * s b) -
        (∑ i, atIncidence f g r s i) ≤ (4 / 3 : ℝ) * Fintype.card I := by
  rw [charge_as_incidence_sum f g hf hg]
  calc
    (∑ i, ((aSize (f i) : ℝ) * share f r i + (bSize (g i) : ℝ) * share g s i -
        atIncidence f g r s i)) ≤ ∑ _ : I, (4 / 3 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := vigoda_port_box_bound (count f (f i)) (aSize (f i))
        (count g (g i)) (bSize (g i)) (count_pos f i) (hcardA _)
        (count_pos g i) (hcardB _) (r (f i)) (s (g i)) (hr _) (hrp _) (hs _) (hsp _)
      simpa only [share, atIncidence, div_mul_eq_mul_div, mul_div_assoc] using hb
    _ = (4 / 3 : ℝ) * Fintype.card I := by simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]

end

end ZeroFreeness.IncidenceMatching

end -- module ZeroFreeness.Coupling.Vigoda.IncidenceMatching

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardConditionalCoupling =====
section

/-! Actual partial couplings of the hard component-flip rows.  Common
root-preserving moves are matched through root replacement, with capacities
computed from the two genuine hard transition laws.
-/

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Transport an output colouring to the other fixed root-colour fibre. -/
def replaceRoot (U : V → C) (v : V) (b : C) : V → C := Function.update U v b

@[simp] lemma replaceRoot_at_root (U : V → C) (v : V) (b : C) :
    replaceRoot U v b v = b := by simp only [replaceRoot, Function.update_self]

lemma replaceRoot_off_root (U : V → C) (v : V) (b : C) (w : V) (hw : w ≠ v) :
    replaceRoot U v b w = U w := by simp only [replaceRoot, ne_eq, hw, not_false_eq_true,
        Function.update_of_ne]

lemma replaceRoot_inverse (U : V → C) (v : V) (a b : C) (hU : U v = a) :
    replaceRoot (replaceRoot U v b) v a = U := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [replaceRoot_at_root, hU]
  · simp only [replaceRoot, ne_eq, hw, not_false_eq_true, Function.update_of_ne]

/-- Match every non-holding output in the original root fibre with the
output having exactly the same off-root colours in the other root fibre.
The minimum of the two actual row probabilities is always available. -/
def commonOffRootPartial (mu nu : FinDist (V → C)) (X Y : V → C) (v : V) :
    PartialCoupling mu nu where
  w U Z := if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    then min (mu.w U) (nu.w Z) else 0
  nonneg U Z := by
    split_ifs
    · exact le_min (mu.nonneg U) (nu.nonneg Z)
    · exact le_rfl
  row_le U := by
    by_cases hU : U v = X v ∧ U ≠ X
    · have hterm (Z : V → C) :
          (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
            then min (mu.w U) (nu.w Z) else 0) =
          if Z = replaceRoot U v (Y v) then min (mu.w U) (nu.w Z) else 0 := by
        exact if_congr ⟨And.right ∘ And.right, fun hz => ⟨hU.1, hU.2, hz⟩⟩ rfl rfl
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inf_le_left]
    · have hterm (Z : V → C) :
          ¬ (U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)) :=
        fun hz => hU ⟨hz.1, hz.2.1⟩
      simp only [if_neg (hterm _), Finset.sum_const_zero]
      exact mu.nonneg U
  col_le Z := by
    have hterm (U : V → C) :
        (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
          then min (mu.w U) (nu.w Z) else 0) ≤
        if U = replaceRoot Z v (X v) then nu.w Z else 0 := by
      by_cases h : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
      · rw [if_pos h]
        have hi : U = replaceRoot Z v (X v) := by
          rw [h.2.2, replaceRoot_inverse U v (X v) (Y v) h.1]
        rw [if_pos hi]
        exact min_le_right _ _
      · rw [if_neg h]
        split_ifs
        · exact nu.nonneg Z
        · exact le_rfl
    exact (Finset.sum_le_sum fun U _ => hterm U).trans_eq (by simp only [Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte])

/-- The common-off-root allocation for the two actual component-flip rows. -/
def hardCommonOffRootPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  commonOffRootPartial (hardStep FX X) (hardStep FY Y) X Y v

@[simp] lemma commonOffRootPartial_holding_row (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (Z : V → C) :
    (commonOffRootPartial mu nu X Y v).w X Z = 0 := by
  simp only [commonOffRootPartial, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]

lemma commonOffRootPartial_changed_root_row (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (U Z : V → C) (hU : U v ≠ X v) :
    (commonOffRootPartial mu nu X Y v).w U Z = 0 := by
  simp only [commonOffRootPartial, ne_eq, hU, false_and, ↓reduceIte]

lemma commonOffRootPartial_changed_root_col (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (U Z : V → C) (hZ : Z v ≠ Y v) :
    (commonOffRootPartial mu nu X Y v).w U Z = 0 := by
  unfold commonOffRootPartial
  apply if_neg
  rintro ⟨_, _, h⟩
  exact hZ (by rw [h, replaceRoot_at_root])

/-- Equal available common-move rates are matched in full. -/
lemma commonOffRootPartial_full_match (mu nu : FinDist (V → C))
    (X Y : V → C) (v : V) (U : V → C) (hroot : U v = X v) (hmove : U ≠ X)
    (hmass : mu.w U = nu.w (replaceRoot U v (Y v))) :
    (commonOffRootPartial mu nu X Y v).w U (replaceRoot U v (Y v)) = mu.w U := by
  change (if U v = X v ∧ U ≠ X ∧ replaceRoot U v (Y v) = replaceRoot U v (Y v)
    then min (mu.w U) (nu.w (replaceRoot U v (Y v))) else 0) = mu.w U
  rw [if_pos ⟨hroot, hmove, rfl⟩, ← hmass, min_self]

lemma replaceRoot_eq_of_agree_off_root (X Y : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) : replaceRoot X v (Y v) = Y := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [replaceRoot_at_root]
  · rw [replaceRoot_off_root _ _ _ _ hw]
    exact hagree w hw

lemma common_component_replacement (X Y : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w) (S : Finset V) (a b : C) (hv : v ∉ S) :
    replaceRoot (flipConfiguration X S a b) v (Y v) = flipConfiguration Y S a b := by
  funext w
  by_cases hw : w = v
  · subst w
    rw [replaceRoot_at_root, flipConfiguration_of_not_mem hv]
  · rw [replaceRoot_off_root _ _ _ _ hw]
    unfold flipConfiguration
    rw [hagree w hw]

/-- A feasible component that is off-root in both hard instances receives
its complete true transition mass in the common matching. -/
theorem hardCommonOffRoot_component_match [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (hpair : RootLocalPair FX FY X Y v a b) (u : V) (c : C) (hc : c ≠ X u)
    (hsets : flipSet FX.graph X u c = flipSet FY.graph Y u c)
    (hv : v ∉ flipSet FX.graph X u c)
    (ha : flipAllowed FX (flipSet FX.graph X u c)
      (flipConfiguration X (flipSet FX.graph X u c) (X u) c)) :
    (hardCommonOffRootPartial FX FY X Y v).w
      (flipConfiguration X (flipSet FX.graph X u c) (X u) c)
      (flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c) =
        vigodaMass (flipSet FX.graph X u c).card /
          ((Fintype.card V : ℝ) * Fintype.card C) := by
  have huv : u ≠ v := by
    intro hu
    exact hv (hu ▸ self_mem_flipSet)
  have hxy := hpair.agree_off_root u huv
  have heq := common_component_replacement X Y v hpair.agree_off_root
    (flipSet FX.graph X u c) (X u) c hv
  have heq' : replaceRoot (flipConfiguration X (flipSet FX.graph X u c) (X u) c) v (Y v) =
      flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c := by
    simpa only [hsets, hxy] using heq
  have hay : flipAllowed FY (flipSet FY.graph Y u c)
      (flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c) := by
    intro w hw
    have hwX : w ∈ flipSet FX.graph X u c := hsets.symm ▸ hw
    have hwv : w ≠ v := fun h => hv (h ▸ hwX)
    rw [← hpair.offRoot_list_eq w hwv, ← heq', replaceRoot_off_root _ _ _ _ hwv]
    exact ha w hwX
  have hmx := hardStep_component_mass FX X u c hc ha
  have hmy := hardStep_component_mass FY Y u c (by simpa only [← hxy] using hc) hay
  have hm : (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X u c) (X u) c) =
      (hardStep FY Y).w (replaceRoot
        (flipConfiguration X (flipSet FX.graph X u c) (X u) c) v (Y v)) := by
    rw [heq', hmx, hmy, hsets]
  rw [← hmx, ← heq']
  apply commonOffRootPartial_full_match
  · exact flipConfiguration_of_not_mem hv
  · intro h
    exact ((flipConfiguration_ne_iff hc u).mpr self_mem_flipSet) (congrFun h u)
  · exact hm

/-- A common-match row has zero mass when its root-replaced output is
infeasible for the other actual hard instance. -/
lemma hardCommonOffRoot_row_zero_of_improper [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V)
    (hY : FY.IsProper Y) (U : V → C)
    (hbad : ¬ FY.IsProper (replaceRoot U v (Y v))) (Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z = 0 := by
  change (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    then min ((hardStep FX X).w U) ((hardStep FY Y).w Z) else 0) = 0
  by_cases h : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
  · rw [if_pos h, h.2.2, hardStep_support hY hbad]
    exact min_eq_right ((hardStep FX X).nonneg U)
  · exact if_neg h

/-- The inverse root replacement detects columns which cannot be used by
any common off-root match. -/
lemma hardCommonOffRoot_col_zero_of_improper [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V)
    (hX : FX.IsProper X) (Z : V → C)
    (hbad : ¬ FX.IsProper (replaceRoot Z v (X v))) (U : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z = 0 := by
  change (if U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    then min ((hardStep FX X).w U) ((hardStep FY Y).w Z) else 0) = 0
  by_cases h : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
  · rw [if_pos h]
    have hinv : replaceRoot Z v (X v) = U := by
      rw [h.2.2, replaceRoot_inverse U v (X v) (Y v) h.1]
    have hbadU : ¬ FX.IsProper U := by simpa only [hinv] using hbad
    rw [hardStep_support hX hbadU]
    exact min_eq_left ((hardStep FY Y).nonneg Z)
  · exact if_neg h

namespace PartialCoupling
variable {S T : Type*} [Fintype S] [Fintype T]
variable {mu : FinDist S} {nu : FinDist T}

/-- Add a specified point mass when it fits the actual residual marginals. -/
def addPoint (kappa : PartialCoupling mu nu) (x : S) (y : T) (p : ℝ)
    (hp : 0 ≤ p) (hleft : p ≤ kappa.leftResidual x)
    (hright : p ≤ kappa.rightResidual y) : PartialCoupling mu nu where
  w u v := kappa.w u v + if u = x ∧ v = y then p else 0
  nonneg u v := add_nonneg (kappa.nonneg u v) (by split_ifs <;> positivity)
  row_le u := by
    rw [Finset.sum_add_distrib]
    by_cases hu : u = x
    · subst u
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      dsimp only [leftResidual] at hleft
      linarith
    · simp only [hu, false_and, if_false, Finset.sum_const_zero, add_zero]
      exact kappa.row_le u
  col_le v := by
    rw [Finset.sum_add_distrib]
    by_cases hv : v = y
    · subst v
      simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      dsimp only [rightResidual] at hright
      linarith
    · simp only [hv, and_false, if_false, Finset.sum_const_zero, add_zero]
      exact kappa.col_le v

/-- A capacity-safe point allocation, using exact residuals and a requested
upper cap.  It is a genuine partial coupling for every finite instance. -/
def matchPointAtMost (kappa : PartialCoupling mu nu) (x : S) (y : T) (cap : ℝ)
    (hcap : 0 ≤ cap) : PartialCoupling mu nu :=
  kappa.addPoint x y (min cap (min (kappa.leftResidual x) (kappa.rightResidual y)))
    (le_min hcap (le_min (kappa.leftResidual_nonneg x) (kappa.rightResidual_nonneg y)))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

lemma matchPointAtMost_full (kappa : PartialCoupling mu nu) (x : S) (y : T) (cap : ℝ)
    (hcap : 0 ≤ cap) (hleft : cap ≤ kappa.leftResidual x)
    (hright : cap ≤ kappa.rightResidual y) (u : S) (v : T) :
    (kappa.matchPointAtMost x y cap hcap).w u v =
      kappa.w u v + if u = x ∧ v = y then cap else 0 := by
  dsimp only [matchPointAtMost, addPoint]
  rw [min_eq_left (le_min hleft hright)]

lemma matchPointAtMost_leftResidual_of_ne (kappa : PartialCoupling mu nu)
    (x : S) (y : T) (cap : ℝ) (hcap : 0 ≤ cap) (u : S) (hu : u ≠ x) :
    (kappa.matchPointAtMost x y cap hcap).leftResidual u = kappa.leftResidual u := by
  simp only [leftResidual, matchPointAtMost, addPoint, hu, false_and, ↓reduceIte, add_zero]

lemma matchPointAtMost_rightResidual_of_ne (kappa : PartialCoupling mu nu)
    (x : S) (y : T) (cap : ℝ) (hcap : 0 ≤ cap) (v : T) (hv : v ≠ y) :
    (kappa.matchPointAtMost x y cap hcap).rightResidual v = kappa.rightResidual v := by
  simp only [rightResidual, matchPointAtMost, addPoint, hv, and_false, ↓reduceIte, add_zero]

/-- Add an incidence matching inside the exact residual capacities. -/
def matchResidualIncidences {J : Type*} [Fintype J]
    (kappa : PartialCoupling mu nu) (f : J → S) (g : J → T) : PartialCoupling mu nu where
  w x y := kappa.w x y +
    IncidenceMatching.matrix f g kappa.leftResidual kappa.rightResidual x y
  nonneg x y := add_nonneg (kappa.nonneg x y)
    (IncidenceMatching.matrix_nonneg f g _ _
      kappa.leftResidual_nonneg kappa.rightResidual_nonneg x y)
  row_le x := by
    rw [Finset.sum_add_distrib]
    have hb := IncidenceMatching.matrix_row_le f g kappa.leftResidual kappa.rightResidual
      kappa.leftResidual_nonneg x
    dsimp only [leftResidual] at hb
    linarith [kappa.row_le x]
  col_le y := by
    rw [Finset.sum_add_distrib]
    have hb := IncidenceMatching.matrix_col_le f g kappa.leftResidual kappa.rightResidual
      kappa.rightResidual_nonneg y
    dsimp only [rightResidual] at hb
    linarith [kappa.col_le y]

end PartialCoupling

/-- The two regular root-to-component allocations, taken from the actual
remaining hard-row capacities after matching common off-root moves.
The incidence allocation can subsequently be applied to this partial plan. -/
def regularRootPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  let CY := flipConfiguration Y (flipSet FY.graph Y u (X v)) (Y u) (X v)
  let DX := flipConfiguration X (flipSet FX.graph X w (Y v)) (X w) (Y v)
  let first := (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX CY
    ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)
  first.matchPointAtMost DX SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardConditionalCoupling

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.RootComponentGeometry =====
section

/-!
# Root components and their actual off-root pieces

The component family is an image of the active root neighbours, so repeated
neighbours of the same component do not create repeated component records.
All properties below follow from graph paths and the concrete flip sets.
-/

namespace ZeroFreeness.RootComponentGeometry

open Finset PottsCI PottsCI.Vigoda
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V C : Type*} [Fintype V]

@[simp] lemma mem_offRootComponent {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} :
    w ∈ offRootComponent F X v a c u ↔
      Relation.ReflTransGen (offRootAlternatingAdj F X v a c) u w := by
  simp only [offRootComponent, mem_filter, mem_univ, true_and]

lemma self_mem_offRootComponent (F : HardListInstance V C) (X : V → C)
    (v u : V) (a c : C) : u ∈ offRootComponent F X v a c u :=
  mem_offRootComponent.mpr .refl

lemma ne_root_of_mem_offRootComponent {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} (hu : u ≠ v)
    (hw : w ∈ offRootComponent F X v a c u) : w ≠ v := by
  rw [mem_offRootComponent] at hw
  induction hw with
  | refl => exact hu
  | tail _ hstep _ => exact hstep.2.1

lemma offRoot_path_symm [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C}
    (h : Relation.ReflTransGen (offRootAlternatingAdj F X v a c) u w) :
    Relation.ReflTransGen (offRootAlternatingAdj F X v a c) w u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.head ⟨hstep.2.1, hstep.1, alternatingAdj_symm hstep.2.2⟩

lemma offRootComponent_eq_of_mem [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} (hw : w ∈ offRootComponent F X v a c u) :
    offRootComponent F X v a c w = offRootComponent F X v a c u := by
  ext z
  simp only [mem_offRootComponent] at hw ⊢
  exact ⟨fun hz => hw.trans hz, fun hz => (offRoot_path_symm hw).trans hz⟩

lemma offRootComponent_disjoint_or_eq [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v u w : V) (a c : C) :
    Disjoint (offRootComponent F X v a c u) (offRootComponent F X v a c w) ∨
      offRootComponent F X v a c u = offRootComponent F X v a c w := by
  by_cases h : Disjoint (offRootComponent F X v a c u) (offRootComponent F X v a c w)
  · exact Or.inl h
  · right
    obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp h
    exact (offRootComponent_eq_of_mem hzu).symm.trans (offRootComponent_eq_of_mem hzw)

def rootNeighbours (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : Finset V :=
  univ.filter fun u => F.graph.Adj v u ∧ X u = c

@[simp] lemma mem_rootNeighbours {F : HardListInstance V C} {X : V → C}
    {v u : V} {c : C} : u ∈ rootNeighbours F X v c ↔ F.graph.Adj v u ∧ X u = c := by
  simp only [rootNeighbours, mem_filter, mem_univ, true_and]

lemma rootNeighbour_ne_root {F : HardListInstance V C} {X : V → C}
    {v u : V} {c : C} (hu : u ∈ rootNeighbours F X v c) : u ≠ v :=
  (mem_rootNeighbours.mp hu).1.ne.symm

/-- Delete the root and take each distinct component meeting a root neighbour. -/
def rootFamily (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    Finset (Finset V) :=
  (rootNeighbours F X v c).image (offRootComponent F X v (X v) c)

theorem mem_root_flipSet_iff [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v w : V} {c : C} (hc : c ≠ X v) :
    w ∈ flipSet F.graph X v c ↔ w = v ∨
      ∃ u ∈ rootNeighbours F X v c, w ∈ offRootComponent F X v (X v) c u := by
  constructor
  · intro hw
    rw [mem_flipSet] at hw
    induction hw with
    | refl => exact Or.inl rfl
    | @tail y z _ hstep ih =>
      by_cases hz : z = v
      · exact Or.inl hz
      · right
        by_cases hy : y = v
        · subst y
          have hzc : X z = c := by
            rcases hstep.2 with h | h
            · exact h.2
            · exact (hc h.1.symm).elim
          exact ⟨z, mem_rootNeighbours.mpr ⟨hstep.1, hzc⟩,
            self_mem_offRootComponent F X v z (X v) c⟩
        · rcases ih with hroot | ⟨u, hu, hpath⟩
          · exact (hy hroot).elim
          · exact ⟨u, hu, mem_offRootComponent.mpr
              ((mem_offRootComponent.mp hpath).tail ⟨hy, hz, hstep⟩)⟩
  · rintro (rfl | ⟨u, hu, hw⟩)
    · exact self_mem_flipSet
    · rw [mem_flipSet]
      have hpath : Relation.ReflTransGen (alternatingAdj F.graph X (X v) c) u w := by
        rw [mem_offRootComponent] at hw
        induction hw with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail hstep.2.2
      exact hpath.head ⟨(mem_rootNeighbours.mp hu).1,
        Or.inl ⟨rfl, (mem_rootNeighbours.mp hu).2⟩⟩

/-- The full root component is the root plus the union of its distinct
off-root components; no component decomposition is assumed. -/
theorem root_flipSet_eq [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    flipSet F.graph X v c = insert v ((rootFamily F X v c).biUnion id) := by
  ext w
  simp only [mem_root_flipSet_iff hc, mem_insert, mem_biUnion, rootFamily, mem_image]
  constructor
  · rintro (h | ⟨u, hu, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨u, hu, rfl⟩, hw⟩
  · rintro (h | ⟨S, ⟨u, hu, rfl⟩, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, hw⟩

lemma rootFamily_nonempty_component {F : HardListInstance V C} {X : V → C}
    {v : V} {c : C} {S : Finset V} (hS : S ∈ rootFamily F X v c) : S.Nonempty := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hS
  exact ⟨u, self_mem_offRootComponent F X v u (X v) c⟩

lemma rootFamily_avoids_root {F : HardListInstance V C} {X : V → C}
    {v : V} {c : C} {S : Finset V} (hS : S ∈ rootFamily F X v c) : v ∉ S := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  intro hv
  exact ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hv rfl

lemma rootFamily_pairwise_disjoint [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) : (rootFamily F X v c : Set (Finset V)).Pairwise Disjoint := by
  intro S hS T hT hne
  obtain ⟨u, _, rfl⟩ := mem_image.mp hS
  obtain ⟨w, _, rfl⟩ := mem_image.mp hT
  exact (offRootComponent_disjoint_or_eq F X v u w (X v) c).resolve_right hne

abbrev RootIncidence (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :=
  {u : V // u ∈ rootNeighbours F X v c}

abbrev RootPiece (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :=
  {S : Finset V // S ∈ rootFamily F X v c}

def componentOf (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : RootIncidence F X v c) : RootPiece F X v c :=
  ⟨offRootComponent F X v (X v) c u, mem_image.mpr ⟨u, u.property, rfl⟩⟩

lemma componentOf_surjective (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    Function.Surjective (componentOf F X v c) := by
  rintro ⟨S, hS⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  exact ⟨⟨u, hu⟩, rfl⟩

lemma incidence_mem_component (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (u : RootIncidence F X v c) : u.val ∈ (componentOf F X v c u).val :=
  self_mem_offRootComponent F X v u (X v) c

lemma component_incidence_count_le (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (S : RootPiece F X v c) : IncidenceMatching.count (componentOf F X v c) S ≤ S.val.card := by
  let toVertex : {u : RootIncidence F X v c // componentOf F X v c u = S} → S.val :=
    fun u => ⟨u.val.val, by
      have hmem := incidence_mem_component F X v c u.val
      rwa [u.property] at hmem⟩
  have hinj : Function.Injective toVertex := by
    intro u w huw
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : S.val => t.val) huw
  have h := Fintype.card_le_of_injective toVertex hinj
  rw [Fintype.card_coe] at h
  simpa only [Fintype.card_subtype, IncidenceMatching.count] using h

/-- Two distinct neighbours of the same root colour need an intermediate
vertex of the other colour if they lie in one alternating component. -/
theorem shared_component_card_ge_three {F : HardListInstance V C} {X : V → C}
    {v u w : V} {a c : C} (hac : a ≠ c) (hu : X u = c) (hw : X w = c)
    (huw : u ≠ w) (hmem : w ∈ offRootComponent F X v a c u) :
    3 ≤ (offRootComponent F X v a c u).card := by
  have hp := mem_offRootComponent.mp hmem
  obtain heq | ⟨z, huz, _⟩ := hp.cases_head
  · exact (huw heq).elim
  · have hza : X z = a := by
      rcases huz.2.2.2 with h | h
      · exact (hac (h.1.symm.trans hu)).elim
      · exact h.2
    have hzu : z ≠ u := fun h => hac (hza.symm.trans (h ▸ hu))
    have hzw : z ≠ w := fun h => hac (hza.symm.trans (h ▸ hw))
    have hzmem : z ∈ offRootComponent F X v a c u :=
      mem_offRootComponent.mpr (.single huz)
    have hsub : ({u, w, z} : Finset V) ⊆ offRootComponent F X v a c u := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact self_mem_offRootComponent F X v _ a c
      · exact hmem
      · exact hzmem
    have h := card_le_card hsub
    simpa only [ge_iff_le, mem_insert, huw, mem_singleton, Ne.symm hzu, or_self, not_false_eq_true,
        card_insert_of_notMem, Ne.symm hzw, card_singleton, Nat.reduceAdd] using h

theorem root_flipSet_card [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    (flipSet F.graph X v c).card = 1 + ∑ S ∈ rootFamily F X v c, S.card := by
  have hnot : v ∉ (rootFamily F X v c).biUnion id := by
    simp only [mem_biUnion]
    rintro ⟨S, hS, hv⟩
    exact rootFamily_avoids_root hS hv
  rw [root_flipSet_eq F X v c hc, card_insert_of_notMem hnot]
  change ((rootFamily F X v c).biUnion fun S => S).card + 1 = _
  rw [card_biUnion (rootFamily_pairwise_disjoint F X v c)]
  simp only [Nat.add_comm, Nat.add_left_cancel_iff]

lemma root_piece_subset_root [Fintype C] {F : HardListInstance V C} {X : V → C}
    {v : V} {c : C} (hc : c ≠ X v) {S : Finset V} (hS : S ∈ rootFamily F X v c) :
    S ⊆ flipSet F.graph X v c := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  intro w hw
  exact (mem_root_flipSet_iff hc).mpr (Or.inr ⟨u, hu, hw⟩)

/-- Root feasibility is exactly root-list feasibility together with the
feasibility of every actual off-root piece. -/
theorem root_flipAllowed_iff [Fintype C] (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) :
    flipAllowed F (flipSet F.graph X v c)
      (flipConfiguration X (flipSet F.graph X v c) (X v) c) ↔
    c ∈ F.list v ∧ ∀ S ∈ rootFamily F X v c,
      flipAllowed F S (flipConfiguration X S (X v) c) := by
  constructor
  · intro h
    constructor
    · simpa only [flipConfiguration_at_start] using h v self_mem_flipSet
    · intro S hS w hw
      have hwroot := root_piece_subset_root hc hS hw
      simpa only [flipConfiguration_of_mem hwroot, flipConfiguration_of_mem hw] using h w hwroot
  · rintro ⟨hv, hp⟩ w hw
    rcases (mem_root_flipSet_iff hc).mp hw with rfl | ⟨u, hu, hwu⟩
    · simpa only [flipConfiguration_at_start] using hv
    · have hS : offRootComponent F X v (X v) c u ∈ rootFamily F X v c :=
        mem_image.mpr ⟨u, hu, rfl⟩
      simpa only [flipConfiguration_of_mem hw, flipConfiguration_of_mem hwu] using
        hp _ hS w hwu

/-- In the opposite colouring the root has neither component colour, so
deleting it does not change this actual component. -/
theorem offRootComponent_eq_flipSet_of_root_colour [Fintype C]
    (F : HardListInstance V C) (X : V → C) (v u : V) (a c : C)
    (hu : X u = c) (hva : X v ≠ a) (hvc : X v ≠ c) :
    offRootComponent F X v a c u = flipSet F.graph X u a := by
  have hrel : offRootAlternatingAdj F X v a c = alternatingAdj F.graph X c a := by
    funext w z
    apply propext
    constructor
    · intro h
      exact alternatingAdj_comm_colours.mp h.2.2
    · intro h
      have h' := alternatingAdj_comm_colours.mp h
      have hw : w ≠ v := by
        intro heq
        subst w
        rcases h'.2 with hh | hh
        · exact hva hh.1
        · exact hvc hh.1
      have hz : z ≠ v := by
        intro heq
        subst z
        rcases h'.2 with hh | hh
        · exact hvc hh.2
        · exact hva hh.2
      exact ⟨hw, hz, h'⟩
  ext w
  simp only [mem_offRootComponent, mem_flipSet, hu, hrel]

theorem _root_.PottsCI.Vigoda.RootLocalPair.rootNeighbours_eq [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    rootNeighbours FX X v c = rootNeighbours FY Y v c := by
  ext u
  simp only [mem_rootNeighbours]
  constructor
  · rintro ⟨hu, hc⟩
    have huv : u ≠ v := hu.ne.symm
    exact ⟨(h.regular_root_edge_iff u c huv hc hca hcb).mp hu,
      (h.agree_off_root u huv).symm.trans hc⟩
  · rintro ⟨hu, hc⟩
    have huv : u ≠ v := hu.ne.symm
    have hXc := (h.agree_off_root u huv).trans hc
    exact ⟨(h.regular_root_edge_iff u c huv hXc hca hcb).mpr hu, hXc⟩

theorem _root_.PottsCI.Vigoda.RootLocalPair.offRootComponent_eq_opposite_flipSet [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b)
    (hu : u ∈ rootNeighbours FX X v c) :
    offRootComponent FX X v a c u = flipSet FY.graph Y u a := by
  rw [h.offRootComponent_eq]
  apply offRootComponent_eq_flipSet_of_root_colour
  · exact (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
      (mem_rootNeighbours.mp hu).2
  · rw [h.Y_root]
    exact h.colours_ne.symm
  · rw [h.Y_root]
    exact hcb.symm

theorem _root_.PottsCI.Vigoda.RootLocalPair.offRoot_flipAllowed_iff [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hu : u ∈ rootNeighbours FX X v c) :
    flipAllowed FX (offRootComponent FX X v a c u)
      (flipConfiguration X (offRootComponent FX X v a c u) a c) ↔
    flipAllowed FY (flipSet FY.graph Y u a)
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  have hset := h.offRootComponent_eq_opposite_flipSet hcb hu
  have huc : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  have hpoint (w : V) (hw : w ∈ offRootComponent FX X v a c u) :
      flipConfiguration X (offRootComponent FX X v a c u) a c w =
        flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a w := by
    have hw' : w ∈ flipSet FY.graph Y u a := hset ▸ hw
    have hwv := ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hw
    rw [flipConfiguration_of_mem hw, flipConfiguration_of_mem hw',
      h.agree_off_root w hwv, huc]
    rcases colour_eq_of_mem_flipSet hw' with hcol | hcol
    · rw [huc] at hcol
      simp only [hcol, hca, ↓reduceIte]
    · simp only [hcol, ↓reduceIte, hca.symm]
  constructor
  · intro hallowed w hw
    have hw' : w ∈ offRootComponent FX X v a c u := hset.symm ▸ hw
    have hwv := ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hw'
    rw [← h.offRoot_list_eq w hwv, ← hpoint w hw']
    exact hallowed w hw'
  · intro hallowed w hw
    have hwv := ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hw
    rw [h.offRoot_list_eq w hwv, hpoint w hw]
    exact hallowed w (hset ▸ hw)

/-- The root proposal's feasibility is determined by the root colour list
and the concrete opposite-side proposals meeting its root neighbours. -/
theorem _root_.PottsCI.Vigoda.RootLocalPair.root_flipAllowed_iff_opposite [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    flipAllowed FX (flipSet FX.graph X v c)
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) ↔
    c ∈ FX.list v ∧ ∀ u ∈ rootNeighbours FX X v c,
      flipAllowed FY (flipSet FY.graph Y u a)
        (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  rw [root_flipAllowed_iff FX X v c (by rwa [h.X_root])]
  apply and_congr_right
  intro _
  constructor
  · intro hallowed u hu
    have hS : offRootComponent FX X v (X v) c u ∈ rootFamily FX X v c :=
      mem_image.mpr ⟨u, hu, rfl⟩
    have hp := hallowed _ hS
    rw [h.X_root] at hp
    exact (h.offRoot_flipAllowed_iff hca hcb hu).mp hp
  · intro hallowed S hS
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
    rw [h.X_root]
    exact (h.offRoot_flipAllowed_iff hca hcb hu).mpr (hallowed u hu)

omit [Fintype V] in
/-- Swapping the two actual instances gives the symmetric colour family. -/
theorem _root_.PottsCI.Vigoda.RootLocalPair.symm
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : RootLocalPair FY FX Y X v b a where
  X_root := h.Y_root
  Y_root := h.X_root
  colours_ne := h.colours_ne.symm
  agree_off_root u hu := (h.agree_off_root u hu).symm
  properX := h.properY
  properY := h.properX
  offRoot_edge_iff u w hu hw := (h.offRoot_edge_iff u w hu hw).symm
  offRoot_list_eq u hu := (h.offRoot_list_eq u hu).symm
  regular_root_edge_iff u c hu huc hcb hca :=
    (h.regular_root_edge_iff u c hu ((h.agree_off_root u hu).trans huc) hca hcb).symm
  root_list_regular_iff c hcb hca := (h.root_list_regular_iff c hca hcb).symm

/-- The two colour families use the very same active regular neighbours. -/
def rootIncidenceEquiv [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    RootIncidence FX X v c ≃ RootIncidence FY Y v c :=
  Equiv.subtypeEquivRight fun u => by rw [h.rootNeighbours_eq hca hcb]

def oppositeComponentOf [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : RootIncidence FX X v c) : RootPiece FY Y v c :=
  componentOf FY Y v c (rootIncidenceEquiv h hca hcb u)

lemma oppositeComponentOf_surjective [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    Function.Surjective (oppositeComponentOf h hca hcb) :=
  (componentOf_surjective FY Y v c).comp (rootIncidenceEquiv h hca hcb).surjective

lemma opposite_component_incidence_count_le [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (S : RootPiece FY Y v c) :
    IncidenceMatching.count (oppositeComponentOf h hca hcb) S ≤ S.val.card := by
  change IncidenceMatching.count
    (fun u => componentOf FY Y v c (rootIncidenceEquiv h hca hcb u)) S ≤ _
  rw [IncidenceMatching.count_comp_equiv]
  exact component_incidence_count_le FY Y v c S

/-- The incidence estimate specialized to actual components of the two
root-local graphs. The incidence bounds are supplied by graph membership. -/
theorem actual_incidence_charge_le_four_thirds [Fintype C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (r : RootPiece FX X v c → ℝ) (s : RootPiece FY Y v c → ℝ)
    (hr : ∀ S, 0 ≤ r S) (hs : ∀ S, 0 ≤ s S)
    (hrp : ∀ S, r S ≤ vigodaMass S.val.card)
    (hsp : ∀ S, s S ≤ vigodaMass S.val.card) :
    (∑ S, (S.val.card : ℝ) * r S) + (∑ S, (S.val.card : ℝ) * s S) -
      (∑ i, IncidenceMatching.atIncidence (componentOf FX X v c)
        (oppositeComponentOf h hca hcb) r s i) ≤
      (4 / 3 : ℝ) * (rootNeighbours FX X v c).card := by
  have hb := IncidenceMatching.incidence_charge_le_four_thirds
    (componentOf FX X v c) (oppositeComponentOf h hca hcb)
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)
    r s (fun S => S.val.card) (fun S => S.val.card) hr hs hrp hsp
    (component_incidence_count_le FX X v c) (opposite_component_incidence_count_le h hca hcb)
  simpa only [Fintype.card_coe] using hb

theorem root_flipSet_card_single_neighbour [Fintype C]
    (F : HardListInstance V C) (X : V → C) (v u : V) (c : C)
    (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u}) :
    (flipSet F.graph X v c).card = 1 + (offRootComponent F X v (X v) c u).card := by
  rw [root_flipSet_card F X v c hc]
  simp only [rootFamily, hN, image_singleton, sum_singleton, Nat.add_left_cancel_iff]

theorem root_flipSet_card_two_neighbours [Fintype C]
    (F : HardListInstance V C) (X : V → C) (v u w : V) (c : C)
    (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u, w})
    (hpieces : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    (flipSet F.graph X v c).card =
      1 + (offRootComponent F X v (X v) c u).card +
        (offRootComponent F X v (X v) c w).card := by
  rw [root_flipSet_card F X v c hc]
  simp only [rootFamily, hN, image_insert, image_singleton, mem_singleton, hpieces,
      not_false_eq_true, sum_insert, sum_singleton, Nat.add_assoc, Nat.add_left_cancel_iff]

end
end ZeroFreeness.RootComponentGeometry

end -- module ZeroFreeness.Coupling.Vigoda.RootComponentGeometry

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRootAllocation =====
section

/-! Root-component allocations with capacities derived from actual graph
geometry, actual feasibility, and actual transition probabilities. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry VigodaArithmetic
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance rootAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardStep_blocked_component_mass [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X) (u : V) (c : C)
    (ha : ¬ flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) = 0 := by
  apply hardStep_support hX
  intro hproper
  exact ha (fun w _ => hproper.2 w)

/-- Every opposite-side component has enough true row mass to receive the
entire feasible root-component move. Blocked root moves contribute zero. -/
theorem regular_root_mass_le_piece_mass [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c) ≤
      (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  by_cases ha : flipAllowed FX (flipSet FX.graph X v c)
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
  · have hb := ((h.root_flipAllowed_iff_opposite hca hcb).mp ha).2 u hu
    have hYu : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
      (mem_rootNeighbours.mp hu).2
    rw [hardStep_component_mass FX X v c (by rwa [h.X_root]) ha,
      hardStep_component_mass FY Y u a (by rw [hYu]; exact hca.symm) hb]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply profile_antitone _ _ (by
      exact flipSet_card_pos (G := FY.graph) (X := Y) (u := u) (c := a))
    apply Finset.card_le_card
    rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
    apply root_piece_subset_root (by rwa [h.X_root])
    rw [← h.X_root]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  · rw [hardStep_blocked_component_mass FX X h.properX v c ha]
    exact (hardStep FY Y).nonneg _

/-- The opposite off-root move recolours an actual root neighbour to the
original root colour. Restoring that root creates a monochromatic edge. -/
theorem regular_piece_inverse_improper
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    ¬ FX.IsProper (replaceRoot
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) v (X v)) := by
  intro hp
  apply hp.1 v u (mem_rootNeighbours.mp hu).1
  rw [replaceRoot_at_root,
    replaceRoot_off_root _ _ _ _ (rootNeighbour_ne_root hu), flipConfiguration_at_start,
    h.X_root]

lemma regular_root_common_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) =
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c) := by
  unfold PartialCoupling.leftResidual
  have hroot : (flipConfiguration X (flipSet FX.graph X v c) (X v) c) v ≠ X v := by
    rwa [flipConfiguration_at_start, h.X_root]
  simp only [hardCommonOffRootPartial,
    commonOffRootPartial_changed_root_row _ _ _ _ _ _ _ hroot,
    Finset.sum_const_zero, sub_zero]

lemma regular_piece_common_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (hardCommonOffRootPartial FX FY X Y v).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) := by
  unfold PartialCoupling.rightResidual
  simp only [hardCommonOffRoot_col_zero_of_improper FX FY X Y v h.properX _
    (regular_piece_inverse_improper h u hu), Finset.sum_const_zero, sub_zero]

/-- The first regular root-to-piece allocation uses the full true root
probability; no capacity or desired-drift hypothesis is supplied. -/
theorem regular_first_match_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
    let mu := hardStep FX X
    ((hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX CY (mu.w RX)
      (mu.nonneg RX)).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = RX ∧ Z = CY then mu.w RX else 0 := by
  dsimp only
  apply PartialCoupling.matchPointAtMost_full
  · rw [regular_root_common_leftResidual h hca]
  · rw [regular_piece_common_rightResidual h u hu]
    exact regular_root_mass_le_piece_mass h hca hcb u hu

lemma regular_piece_no_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    v ∉ flipSet FY.graph Y u a := by
  rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
  intro hv
  exact ne_root_of_mem_offRootComponent (rootNeighbour_ne_root hu) hv rfl

lemma regular_root_common_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hcb : c ≠ b) :
    (hardCommonOffRootPartial FX FY X Y v).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) =
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) := by
  unfold PartialCoupling.rightResidual
  have hroot : (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) v ≠ Y v := by
    rwa [flipConfiguration_at_start, h.Y_root]
  simp only [hardCommonOffRootPartial,
    commonOffRootPartial_changed_root_col _ _ _ _ _ _ _ hroot,
    Finset.sum_const_zero, sub_zero]

lemma regular_piece_common_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b)
    (w : V) (hw : w ∈ rootNeighbours FY Y v c) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual
      (flipConfiguration X (flipSet FX.graph X w b) (X w) b) =
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X w b) (X w) b) := by
  unfold PartialCoupling.leftResidual
  simp only [hardCommonOffRoot_row_zero_of_improper FX FY X Y v h.properY _
    (regular_piece_inverse_improper h.symm w hw), Finset.sum_const_zero, sub_zero]

/-- Both root allocations fit in full and occupy distinct actual rows and
columns. This is the exact two-point part of the regular-colour plan. -/
theorem regularRootPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
    let DX := flipConfiguration X (flipSet FX.graph X w b) (X w) b
    (regularRootPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        (if U = RX ∧ Z = CY then (hardStep FX X).w RX else 0) +
        (if U = DX ∧ Z = SY then (hardStep FY Y).w SY else 0) := by
  dsimp only
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
  let DX := flipConfiguration X (flipSet FX.graph X w b) (X w) b
  let kappa := hardCommonOffRootPartial FX FY X Y v
  let first := kappa.matchPointAtMost RX CY ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)
  have hDX : DX v = X v := flipConfiguration_of_not_mem (regular_piece_no_root h.symm hca w hw)
  have hCY : CY v = Y v := flipConfiguration_of_not_mem (regular_piece_no_root h hcb u hu)
  have hRX : RX v = c := flipConfiguration_at_start
  have hSY : SY v = c := flipConfiguration_at_start
  have hrow : DX ≠ RX := by
    intro hh
    have hc := congrFun hh v
    rw [hDX, hRX, h.X_root] at hc
    exact hca hc.symm
  have hcol : SY ≠ CY := by
    intro hh
    have hc := congrFun hh v
    rw [hSY, hCY, h.Y_root] at hc
    exact hcb hc
  have hleft : (hardStep FY Y).w SY ≤ first.leftResidual DX := by
    rw [PartialCoupling.matchPointAtMost_leftResidual_of_ne _ _ _ _ _ _ hrow]
    rw [regular_piece_common_leftResidual h w hw]
    exact regular_root_mass_le_piece_mass h.symm hcb hca w hw
  have hright : (hardStep FY Y).w SY ≤ first.rightResidual SY := by
    rw [PartialCoupling.matchPointAtMost_rightResidual_of_ne _ _ _ _ _ _ hcol]
    rw [regular_root_common_rightResidual h hcb]
  have hsecond := PartialCoupling.matchPointAtMost_full first DX SY ((hardStep FY Y).w SY)
    ((hardStep FY Y).nonneg SY) hleft hright U Z
  have hfirst := regular_first_match_full h hca hcb u hu U Z
  have hCYdef : flipConfiguration Y (flipSet FY.graph Y u (X v)) (Y u) (X v) = CY := by
    dsimp only [CY]
    rw [h.X_root]
  have hDXdef : flipConfiguration X (flipSet FX.graph X w (Y v)) (X w) (Y v) = DX := by
    dsimp only [DX]
    rw [h.Y_root]
  have hplan : regularRootPartial FX FY X Y v c u w =
      first.matchPointAtMost DX SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY) := by
    unfold regularRootPartial
    dsimp only
    rw [hCYdef, hDXdef]
  rw [hplan, hsecond, hfirst]

/-- Exact column residuals after both regular root allocations. -/
theorem regularRootPartial_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    let CY := flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a
    (regularRootPartial FX FY X Y v c u w).rightResidual Z =
      (hardCommonOffRootPartial FX FY X Y v).rightResidual Z -
        (if Z = CY then (hardStep FX X).w RX else 0) -
        (if Z = SY then (hardStep FY Y).w SY else 0) := by
  dsimp only
  unfold PartialCoupling.rightResidual
  simp_rw [regularRootPartial_full h hca hcb u w hu hw]
  simp only [Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Exact row residuals after both regular root allocations. -/
theorem regularRootPartial_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    let DX := flipConfiguration X (flipSet FX.graph X w b) (X w) b
    (regularRootPartial FX FY X Y v c u w).leftResidual U =
      (hardCommonOffRootPartial FX FY X Y v).leftResidual U -
        (if U = RX then (hardStep FX X).w RX else 0) -
        (if U = DX then (hardStep FY Y).w SY else 0) := by
  dsimp only
  unfold PartialCoupling.leftResidual
  simp_rw [regularRootPartial_full h hca hcb u w hu hw]
  have hsum (R T : V → C) (p : ℝ) : (∑ Z, if U = R ∧ Z = T then p else 0) =
      if U = R then p else 0 := by
    by_cases hu : U = R <;> simp only [hu, true_and, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, false_and, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, hsum]
  ring

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRootAllocation

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardMoveSeparation =====
section

/-! Distinct colour groups occupy disjoint true non-holding move rows. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]

/-- The other colour in a nontrivial component move is recoverable from
its output when one of the two colours is fixed. -/
theorem component_move_colour_unique (G : SimpleGraph V) (X : V → C)
    (u w : V) (b c d : C) (huc : X u = c) (hwd : X w = d) (hcb : c ≠ b)
    (heq : flipConfiguration X (flipSet G X u b) (X u) b =
      flipConfiguration X (flipSet G X w b) (X w) b) : c = d := by
  have hchange : flipConfiguration X (flipSet G X w b) (X w) b u = b := by
    rw [← heq, flipConfiguration_at_start]
  have humem : u ∈ flipSet G X w b := by
    by_contra hu
    rw [flipConfiguration_of_not_mem hu, huc] at hchange
    exact hcb hchange
  rcases colour_eq_of_mem_flipSet humem with hc | hc
  · exact huc.symm.trans (hc.trans hwd)
  · exact (hcb (huc.symm.trans hc)).elim

/-- Actual rows belonging to one regular colour: its root move, or an
opposite-root-colour off-root move at one of its incidences. -/
def regularMoveRows (F : HardListInstance V C) (X : V → C) (v : V) (b c : C) :
    Finset (V → C) :=
  insert (flipConfiguration X (flipSet F.graph X v c) (X v) c)
    ((rootNeighbours F X v c).image
      (fun u => flipConfiguration X (flipSet F.graph X u b) (X u) b))

lemma mem_regularMoveRows (F : HardListInstance V C) (X : V → C) (v : V) (b c : C)
    (U : V → C) : U ∈ regularMoveRows F X v b c ↔
      U = flipConfiguration X (flipSet F.graph X v c) (X v) c ∨
      ∃ u ∈ rootNeighbours F X v c,
        U = flipConfiguration X (flipSet F.graph X u b) (X u) b := by
  simp only [regularMoveRows, Finset.mem_insert, Finset.mem_image]
  exact or_congr_right (by
    constructor
    · rintro ⟨u, hu, hU⟩
      exact ⟨u, hu, hU.symm⟩
    · rintro ⟨u, hu, hU⟩
      exact ⟨u, hu, hU.symm⟩)

/-- Regular colour groups have disjoint actual output rows; root colours
are read at the root, and off-root colours from their nontrivial move. -/
theorem regularMoveRows_disjoint
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c d : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d) :
    Disjoint (regularMoveRows FX X v b c) (regularMoveRows FX X v b d) := by
  apply Finset.disjoint_left.mpr
  intro U hUc hUd
  rcases (mem_regularMoveRows FX X v b c U).mp hUc with rfl | ⟨u, hu, rfl⟩
  · rcases (mem_regularMoveRows FX X v b d _).mp hUd with heq | ⟨w, hw, heq⟩
    · have hc := congrFun heq v
      simp only [flipConfiguration_at_start] at hc
      exact hcd hc
    · have hwY : w ∈ rootNeighbours FY Y v d := (h.rootNeighbours_eq hda hdb) ▸ hw
      have hnot := regular_piece_no_root h.symm hda w hwY
      have hc := congrFun heq v
      rw [flipConfiguration_at_start, flipConfiguration_of_not_mem hnot, h.X_root] at hc
      exact hca hc
  · rcases (mem_regularMoveRows FX X v b d _).mp hUd with heq | ⟨w, hw, heq⟩
    · have huY : u ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hu
      have hnot := regular_piece_no_root h.symm hca u huY
      have hc := congrFun heq v
      rw [flipConfiguration_of_not_mem hnot, flipConfiguration_at_start, h.X_root] at hc
      exact hda hc.symm
    · exact hcd (component_move_colour_unique FX.graph X u w b c d
        (mem_rootNeighbours.mp hu).2 (mem_rootNeighbours.mp hw).2 hcb heq)

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardMoveSeparation

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardMatchCost =====
section

/-! Hamming costs of the actual prescribed component matches. -/

namespace PottsCI.Vigoda
open Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V]

/-- A root component matched with one of its off-root pieces disagrees
exactly on the other pieces and on the root itself. -/
theorem root_offRoot_match_ham {X Y : V → C} {v : V} {R S : Finset V} {a b c : C}
    (hXa : X v = a) (hYb : Y v = b) (hac : a ≠ c) (hbc : b ≠ c)
    (hagree : ∀ w, w ≠ v → X w = Y w) (hvR : v ∈ R) (hvS : v ∉ S)
    (hsub : S ⊆ R) (hcol : ∀ w ∈ R, X w = a ∨ X w = c) :
    ham (flipConfiguration X R a c) (flipConfiguration Y S a c) =
      (R.card : ℝ) - S.card := by
  have heq : (univ.filter fun w => flipConfiguration X R a c w ≠
      flipConfiguration Y S a c w) = R \ S := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hwv : w = v
    · subst w
      simp only [flipConfiguration, hvR, ↓reduceIte, hXa, hvS, hYb, ne_eq, hbc.symm,
          not_false_eq_true, and_self]
    · have ha := hagree w hwv
      by_cases hwS : w ∈ S
      · have hwR := hsub hwS
        simp only [flipConfiguration, hwR, ↓reduceIte, ha, hwS, ne_eq, not_true_eq_false, and_false]
      · by_cases hwR : w ∈ R
        · rcases hcol w hwR with hwa | hwc
          · have hy : Y w = a := ha.symm.trans hwa
            simp only [flipConfiguration, hwR, ↓reduceIte, hwa, hwS, hy, ne_eq, hac.symm,
                not_false_eq_true, and_self]
          · have hy : Y w = c := ha.symm.trans hwc
            simp only [flipConfiguration, hwR, ↓reduceIte, hwc, hac.symm, hwS, hy, ne_eq, hac,
                not_false_eq_true, and_self]
        · simp only [flipConfiguration, hwR, ↓reduceIte, ha, hwS, ne_eq, not_true_eq_false,
            not_false_eq_true, and_true]
  unfold ham hamCard
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

omit [Fintype V] in
/-- In the one-neighbour root-colour case, matching the root move to the
whole off-root component coalesces the two configurations. -/
theorem root_offRoot_match_coalesces {X Y : V → C} {v : V} {S : Finset V} {a b : C}
    (hXa : X v = a) (hYb : Y v = b) (hagree : ∀ w, w ≠ v → X w = Y w)
    (hv : v ∉ S) :
    flipConfiguration X (insert v S) a b = flipConfiguration Y S a b := by
  funext w
  by_cases hw : w = v
  · subst w
    simp only [flipConfiguration, mem_insert, hv, or_false, ↓reduceIte, hXa, hYb]
  · simp only [flipConfiguration, mem_insert, hw, false_or, hagree w hw]

/-- A root-colour move paired with holding removes the root disagreement
and can create disagreements only on the other vertices of its component. -/
theorem root_holding_match_ham {X Y : V → C} {v : V} {S : Finset V} {a b : C}
    (hXa : X v = a) (hYb : Y v = b) (hab : a ≠ b)
    (hagree : ∀ w, w ≠ v → X w = Y w) (hv : v ∈ S)
    (hcol : ∀ w ∈ S, X w = a ∨ X w = b) :
    ham (flipConfiguration X S a b) Y = (S.card : ℝ) - 1 := by
  have heq : (univ.filter fun w => flipConfiguration X S a b w ≠ Y w) = S.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hwv : w = v
    · subst w
      simp only [flipConfiguration, hv, ↓reduceIte, hXa, hYb, ne_eq, not_true_eq_false, and_true]
    · have ha := hagree w hwv
      by_cases hw : w ∈ S
      · rcases hcol w hw with hwa | hwb
        · simp only [flipConfiguration, hw, ↓reduceIte, hwa, ← ha, ne_eq, hab.symm,
            not_false_eq_true, hwv, and_self]
        · simp only [flipConfiguration, hw, ↓reduceIte, hwb, hab.symm, ← ha, ne_eq, hab,
            not_false_eq_true, hwv, and_self]
      · simp only [flipConfiguration, hw, ↓reduceIte, ha, ne_eq, not_true_eq_false, hwv,
          not_false_eq_true, and_false]
  unfold ham hamCard
  rw [heq, Finset.card_erase_of_mem hv,
    Nat.cast_sub (Finset.one_le_card.mpr ⟨v, hv⟩), Nat.cast_one]

/-- When two residual moves share an incidence, the union-support bound
saves at least one unit over their separate size charges. -/
theorem intersecting_moves_ham_drift_le {X Y X' Y' : V → C} {v : V} {S T : Finset V}
    (hagree : ∀ w, w ≠ v → X w = Y w)
    (hX : ∀ w, w ∉ S → X' w = X w) (hY : ∀ w, w ∉ T → Y' w = Y w)
    (hne : (S ∩ T).Nonempty) :
    ham X' Y' - 1 ≤ (S.card : ℝ) + T.card - 1 := by
  have hsub : (univ.filter fun w => X' w ≠ Y' w) ⊆ insert v (S ∪ T) := by
    intro w hw
    by_contra hn
    have hn' : w ≠ v ∧ w ∉ S ∧ w ∉ T := by simpa only [ne_eq, mem_insert, mem_union,
        not_or] using hn
    have hdis := (Finset.mem_filter.mp hw).2
    rw [hX w hn'.2.1, hY w hn'.2.2, hagree w hn'.1] at hdis
    exact hdis rfl
  have hc : hamCard X' Y' ≤ S.card + T.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le v (S ∪ T)
    have h3 := Finset.card_union_add_card_inter S T
    have h4 := Finset.card_pos.mpr hne
    unfold hamCard
    omega
  have hreal : ham X' Y' ≤ (S.card : ℝ) + T.card := by
    unfold ham
    exact_mod_cast hc
  linarith

end
end PottsCI.Vigoda

end -- module ZeroFreeness.Coupling.Vigoda.HardMatchCost

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRegularAllocation =====
section

/-! Concrete regular-colour plans: full root matches followed by incidence
matching on the exact residual transition capacities. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularAllocationFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

def regularIncidenceLeft (FX : HardListInstance V C) (X Y : V → C) (v : V) (c : C)
    (i : RootIncidence FX X v c) : V → C :=
  flipConfiguration X (flipSet FX.graph X i.val (Y v)) (X i.val) (Y v)

def regularIncidenceRight (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C)
    (i : RootIncidence FX X v c) : V → C :=
  flipConfiguration Y (flipSet FY.graph Y i.val (X v)) (Y i.val) (X v)

/-- This is a concrete partial coupling of the original hard rows; the
incidence matrix acts on actual output colourings and exact residuals. -/
def regularColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  (regularRootPartial FX FY X Y v c u w).matchResidualIncidences
    (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)

lemma regularIncidenceLeft_mem {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (i : RootIncidence FX X v c) :
    regularIncidenceLeft FX X Y v c i ∈ regularMoveRows FX X v b c := by
  apply (mem_regularMoveRows FX X v b c _).mpr
  right
  refine ⟨i.val, i.property, ?_⟩
  simp only [regularIncidenceLeft, h.Y_root]

lemma regularIncidenceRight_mem {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (i : RootIncidence FX X v c) :
    regularIncidenceRight FX FY X Y v c i ∈ regularMoveRows FY Y v a c := by
  apply (mem_regularMoveRows FY Y v a c _).mpr
  right
  refine ⟨i.val, (h.rootNeighbours_eq hca hcb) ▸ i.property, ?_⟩
  simp only [regularIncidenceRight, h.X_root]

/-- The actual two incidence moves share the physical neighbour, and
therefore save at least one over the two separate component-size charges. -/
theorem regularIncidence_ham_drift_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (i : RootIncidence FX X v c) :
    ham (regularIncidenceLeft FX X Y v c i) (regularIncidenceRight FX FY X Y v c i) - 1 ≤
      ((flipSet FX.graph X i.val (Y v)).card : ℝ) +
        (flipSet FY.graph Y i.val (X v)).card - 1 := by
  apply intersecting_moves_ham_drift_le h.agree_off_root
    (fun w hw => flipConfiguration_of_not_mem hw)
    (fun w hw => flipConfiguration_of_not_mem hw)
  exact ⟨i.val, Finset.mem_inter.mpr ⟨self_mem_flipSet, self_mem_flipSet⟩⟩

lemma regularColourPartial_ge_common [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (u w : V)
    (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤
      (regularColourPartial FX FY X Y v c u w).w U Z := by
  have hpoint {mu nu : FinDist (V → C)} (k : PartialCoupling mu nu)
      (R S : V → C) (cap : ℝ) (hcap : 0 ≤ cap) :
      k.w U Z ≤ (k.matchPointAtMost R S cap hcap).w U Z := by
    change k.w U Z ≤ k.w U Z + if U = R ∧ Z = S then
      min cap (min (k.leftResidual R) (k.rightResidual S)) else 0
    apply le_add_of_nonneg_right
    split_ifs
    · exact le_min hcap (le_min (k.leftResidual_nonneg R) (k.rightResidual_nonneg S))
    · exact le_rfl
  apply (le_trans (hpoint _ _ _ _ _) (hpoint _ _ _ _ _)).trans
  change (regularRootPartial FX FY X Y v c u w).w U Z ≤
    (regularRootPartial FX FY X Y v c u w).w U Z + _
  apply le_add_of_nonneg_right
  exact IncidenceMatching.matrix_nonneg _ _ _ _
    (PartialCoupling.leftResidual_nonneg _) (PartialCoupling.rightResidual_nonneg _) U Z
  exact (hardStep FY Y).nonneg _

lemma regularRootPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (regularRootPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hr : U ≠ flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
    intro hUeq
    exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inl hUeq))
  have hd : U ≠ flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
    intro hUeq
    have hwX : w ∈ rootNeighbours FX X v c := (h.rootNeighbours_eq hca hcb).symm ▸ hw
    exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inr ⟨w, hwX, hUeq⟩))
  have heq := regularRootPartial_full h hca hcb u w hu hw U Z
  simpa only [hr, hd, false_and, if_false, add_zero] using heq

lemma regularRootPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (regularRootPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hr : Z ≠ flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
    intro hZeq
    exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inl hZeq))
  have hc : Z ≠ flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a := by
    intro hZeq
    have huY : u ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hu
    exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inr ⟨u, huY, hZeq⟩))
  have heq := regularRootPartial_full h hca hcb u w hu hw U Z
  simpa only [hr, hc, and_false, if_false, add_zero] using heq

lemma regularColourPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (regularColourPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  change (regularRootPartial FX FY X Y v c u w).w U Z + _ = _
  rw [regularRootPartial_eq_common_off_rows h hca hcb u w hu hw U Z hU]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨heq, _⟩
  exact hU (heq ▸ regularIncidenceLeft_mem h i)

lemma regularColourPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FY Y v c)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (regularColourPartial FX FY X Y v c u w).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  change (regularRootPartial FX FY X Y v c u w).w U Z + _ = _
  rw [regularRootPartial_eq_common_off_cols h hca hcb u w hu hw U Z hZ]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨_, heq⟩
  exact hZ (heq ▸ regularIncidenceRight_mem h hca hcb i)

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRegularAllocation

-- ===== transplanted module ZeroFreeness.Coupling.Foundations.PartialCombining =====
section

/-! Combine finite partial-coupling increments on disjoint row/column blocks. -/
namespace ZeroFreeness.PartialCoupling
open PottsCI
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {S T K : Type*} [Fintype S] [Fintype T] [Fintype K]
variable {mu : FinDist S} {nu : FinDist T}

def combineDisjoint (base : PartialCoupling mu nu) (plans : K → PartialCoupling mu nu)
    (rows : K → Finset S) (cols : K → Finset T)
    (hge : ∀ k x y, base.w x y ≤ (plans k).w x y)
    (hrow : ∀ k x y, x ∉ rows k → (plans k).w x y = base.w x y)
    (hcol : ∀ k x y, y ∉ cols k → (plans k).w x y = base.w x y)
    (hrows : ∀ k l, k ≠ l → Disjoint (rows k) (rows l))
    (hcols : ∀ k l, k ≠ l → Disjoint (cols k) (cols l)) : PartialCoupling mu nu where
  w x y := base.w x y + ∑ k, ((plans k).w x y - base.w x y)
  nonneg x y := add_nonneg (base.nonneg x y)
    (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hge k x y))
  row_le x := by
    by_cases hex : ∃ k, x ∈ rows k
    · obtain ⟨k, hk⟩ := hex
      have heq (y : T) : base.w x y + ∑ l, ((plans l).w x y - base.w x y) = (plans k).w x y := by
        rw [Finset.sum_eq_single k]
        · ring
        · intro l _ hl
          have hxl : x ∉ rows l := fun hxl =>
            (Finset.disjoint_left.mp (hrows k l hl.symm)) hk hxl
          rw [hrow l x y hxl, sub_self]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      simp_rw [heq]
      exact (plans k).row_le x
    · have heq (y : T) : base.w x y + ∑ k, ((plans k).w x y - base.w x y) = base.w x y := by
        have hz (k : K) : (plans k).w x y - base.w x y = 0 := by
          rw [hrow k x y (fun hx => hex ⟨k, hx⟩), sub_self]
        simp only [hz, Finset.sum_const_zero, add_zero]
      simp_rw [heq]
      exact base.row_le x
  col_le y := by
    by_cases hex : ∃ k, y ∈ cols k
    · obtain ⟨k, hk⟩ := hex
      have heq (x : S) : base.w x y + ∑ l, ((plans l).w x y - base.w x y) = (plans k).w x y := by
        rw [Finset.sum_eq_single k]
        · ring
        · intro l _ hl
          have hyl : y ∉ cols l := fun hyl =>
            (Finset.disjoint_left.mp (hcols k l hl.symm)) hk hyl
          rw [hcol l x y hyl, sub_self]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      simp_rw [heq]
      exact (plans k).col_le y
    · have heq (x : S) : base.w x y + ∑ k, ((plans k).w x y - base.w x y) = base.w x y := by
        have hz (k : K) : (plans k).w x y - base.w x y = 0 := by
          rw [hcol k x y (fun hy => hex ⟨k, hy⟩), sub_self]
        simp only [hz, Finset.sum_const_zero, add_zero]
      simp_rw [heq]
      exact base.col_le y

end
end ZeroFreeness.PartialCoupling

end -- module ZeroFreeness.Coupling.Foundations.PartialCombining

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.RegularColourCharge =====
section

/-! Actual regular-colour charges from root-local graph components. -/
namespace ZeroFreeness.RegularColourCharge

open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V C : Type*} [Fintype V] [Fintype C]

def selectedRepresentative (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : V :=
  if h : (rootNeighbours F X v c).Nonempty then
    Classical.choose ((rootNeighbours F X v c).exists_max_image
      (fun u => (offRootComponent F X v (X v) c u).card) h)
  else v

def largestPiece (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : Finset V :=
  offRootComponent F X v (X v) c (selectedRepresentative F X v c)

omit [Fintype C] in
lemma selectedRepresentative_mem (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) :
    selectedRepresentative F X v c ∈ rootNeighbours F X v c := by
  simp only [selectedRepresentative, dif_pos hN]
  exact (Classical.choose_spec ((rootNeighbours F X v c).exists_max_image
    (fun u => (offRootComponent F X v (X v) c u).card) hN)).1

omit [Fintype C] in
lemma largestPiece_mem (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) : largestPiece F X v c ∈ rootFamily F X v c :=
  mem_image.mpr ⟨_, selectedRepresentative_mem F X v c hN, rfl⟩

omit [Fintype C] in
lemma largestPiece_max (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) (S : Finset V)
    (hS : S ∈ rootFamily F X v c) : S.card ≤ (largestPiece F X v c).card := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hS
  simp only [largestPiece, selectedRepresentative, dif_pos hN]
  exact (Classical.choose_spec ((rootNeighbours F X v c).exists_max_image
    (fun u => (offRootComponent F X v (X v) c u).card) hN)).2 u hu

def pieceRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : ℝ :=
  if flipAllowed F S (flipConfiguration X S (X v) c) then vigodaMass S.card else 0

def rootRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  if flipAllowed F (flipSet F.graph X v c)
    (flipConfiguration X (flipSet F.graph X v c) (X v) c)
  then vigodaMass (flipSet F.graph X v c).card else 0

def residual (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : ℝ :=
  pieceRate F X v c S - if S = largestPiece F X v c then rootRate F X v c else 0

def rootCharge (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  ((flipSet F.graph X v c).card - (largestPiece F X v c).card - 1 : ℝ) * rootRate F X v c

omit [Fintype V] [Fintype C] in
lemma pieceRate_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) :
    0 ≤ pieceRate F X v c S := by
  unfold pieceRate
  split_ifs
  · exact vigodaMass_nonneg _
  · exact le_rfl

omit [Fintype V] [Fintype C] in
lemma pieceRate_le_profile (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) :
    pieceRate F X v c S ≤ vigodaMass S.card := by
  unfold pieceRate
  split_ifs
  · exact le_rfl
  · exact vigodaMass_nonneg _

omit [Fintype C] in
lemma rootRate_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    0 ≤ rootRate F X v c := by
  unfold rootRate
  split_ifs
  · exact vigodaMass_nonneg _
  · exact le_rfl

lemma rootRate_le_pieceRate (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (S : Finset V) (hS : S ∈ rootFamily F X v c) :
    rootRate F X v c ≤ pieceRate F X v c S := by
  unfold rootRate
  split_ifs with hroot
  · have hp := ((root_flipAllowed_iff F X v c hc).mp hroot).2 S hS
    rw [pieceRate, if_pos hp]
    exact profile_antitone _ _ (card_pos.mpr (rootFamily_nonempty_component hS))
      (card_le_card (root_piece_subset_root hc hS))
  · exact pieceRate_nonneg F X v c S

lemma residual_nonneg (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ≠ X v) (S : RootPiece F X v c) : 0 ≤ residual F X v c S := by
  unfold residual
  split_ifs
  · exact sub_nonneg.mpr (rootRate_le_pieceRate F X v c hc S S.property)
  · simpa only [sub_zero] using pieceRate_nonneg F X v c S

omit [Fintype C] in
lemma residual_le_profile (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (S : Finset V) : residual F X v c S ≤ vigodaMass S.card := by
  have hr := rootRate_nonneg F X v c
  have hp := pieceRate_le_profile F X v c S
  unfold residual
  split_ifs <;> linarith

lemma rootRate_zero_of_unavailable (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hc : c ∉ F.list v) : rootRate F X v c = 0 := by
  unfold rootRate
  rw [if_neg]
  intro hallowed
  apply hc
  simpa only [flipConfiguration_at_start] using hallowed v self_mem_flipSet

omit [Fintype C] in
lemma rootCharge_le_four_twenty_firsts (F : HardListInstance V C) (X : V → C) (v : V) (c : C)
    (hN : (rootNeighbours F X v c).Nonempty) : rootCharge F X v c ≤ 4 / 21 := by
  have hSpos : 1 ≤ (largestPiece F X v c).card :=
    card_pos.mpr (rootFamily_nonempty_component (largestPiece_mem F X v c hN))
  have hSposR : (1 : ℝ) ≤ (largestPiece F X v c).card := by exact_mod_cast hSpos
  unfold rootCharge rootRate
  split_ifs
  · have hp := vigodaMass_nonneg (flipSet F.graph X v c).card
    have hb := vigoda_central_bound (flipSet F.graph X v c).card
    nlinarith
  · norm_num

def offRootCharge {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) : ℝ :=
  (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * residual FX X v c S) +
  (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * residual FY Y v c S) -
  ∑ i, IncidenceMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
    (fun S => residual FX X v c S) (fun S => residual FY Y v c S) i

def perColourCharge {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) : ℝ :=
  if (rootNeighbours FX X v c).Nonempty then
    rootCharge FX X v c + rootCharge FY Y v c + offRootCharge h hca hcb
  else -(if c ∈ FX.list v then 1 else 0)

lemma offRootCharge_le_four_thirds {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    offRootCharge h hca hcb ≤ (4 / 3 : ℝ) * (rootNeighbours FX X v c).card := by
  exact actual_incidence_charge_le_four_thirds h hca hcb _ _
    (residual_nonneg FX X v c (by rwa [h.X_root]))
    (residual_nonneg FY Y v c (by rwa [h.Y_root]))
    (fun S => residual_le_profile FX X v c S)
    (fun S => residual_le_profile FY Y v c S)

theorem perColourCharge_le_of_three_le {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hm : 3 ≤ (rootNeighbours FX X v c).card) :
    perColourCharge h hca hcb ≤ (11 / 6 : ℝ) * (rootNeighbours FX X v c).card -
      if c ∈ FX.list v then 1 else 0 := by
  have hNX : (rootNeighbours FX X v c).Nonempty := card_pos.mp (by omega)
  have hNY : (rootNeighbours FY Y v c).Nonempty := by rwa [← h.rootNeighbours_eq hca hcb]
  rw [perColourCharge, if_pos hNX]
  have hRX := rootCharge_le_four_twenty_firsts FX X v c hNX
  have hRY := rootCharge_le_four_twenty_firsts FY Y v c hNY
  have hO := offRootCharge_le_four_thirds h hca hcb
  have hnum := regular_high_multiplicity_arithmetic _ hm
  split_ifs <;> linarith

theorem perColourCharge_le_of_unavailable {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hc : c ∉ FX.list v) :
    perColourCharge h hca hcb ≤ (11 / 6 : ℝ) * (rootNeighbours FX X v c).card := by
  have hcY : c ∉ FY.list v := fun hcY => hc ((h.root_list_regular_iff c hca hcb).mpr hcY)
  unfold perColourCharge
  split_ifs with hN
  · have hO := offRootCharge_le_four_thirds h hca hcb
    simp only [rootCharge, rootRate_zero_of_unavailable FX X v c hc,
      rootRate_zero_of_unavailable FY Y v c hcY, mul_zero, zero_add]
    have hm : (0 : ℝ) ≤ (rootNeighbours FX X v c).card := Nat.cast_nonneg _
    linarith
  · norm_num [hc]

omit [Fintype C] in
lemma largestPiece_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hN : rootNeighbours F X v c = {u}) :
    largestPiece F X v c = offRootComponent F X v (X v) c u := by
  have hm := selectedRepresentative_mem F X v c (by rw [hN]; exact singleton_nonempty _)
  have hu : selectedRepresentative F X v c = u := by simpa only [hN, mem_singleton] using hm
  simp only [largestPiece, hu]

lemma rootCharge_zero_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u}) :
    rootCharge F X v c = 0 := by
  unfold rootCharge
  rw [root_flipSet_card_single_neighbour F X v u c hc hN,
    largestPiece_single_neighbour F X v u c hN]
  push_cast
  ring

lemma residual_le_diff_single_neighbour (F : HardListInstance V C) (X : V → C)
    (v u : V) (c : C) (hc : c ≠ X v) (hav : c ∈ F.list v)
    (hN : rootNeighbours F X v c = {u}) (S : RootPiece F X v c) :
    residual F X v c S ≤ profileDiff S.val.card := by
  have hS : S.val = offRootComponent F X v (X v) c u := by
    have hm := S.property
    simpa only [rootFamily, hN, image_singleton, mem_singleton] using hm
  have hroot : flipAllowed F (flipSet F.graph X v c)
      (flipConfiguration X (flipSet F.graph X v c) (X v) c) ↔
      flipAllowed F S.val (flipConfiguration X S.val (X v) c) := by
    rw [root_flipAllowed_iff F X v c hc]
    simp only [hav, rootFamily, hN, image_singleton, mem_singleton, forall_eq, true_and, hS]
  have hsize : (flipSet F.graph X v c).card = S.val.card + 1 := by
    rw [root_flipSet_card_single_neighbour F X v u c hc hN, hS]
    omega
  have hlargest : S.val = largestPiece F X v c := by
    rw [largestPiece_single_neighbour F X v u c hN]
    exact hS
  unfold residual pieceRate rootRate
  rw [if_pos hlargest, hroot, hsize]
  split_ifs
  · exact le_rfl
  · simpa only [sub_self, ge_iff_le] using profileDiff_nonneg S.val.card
      (card_pos.mpr (rootFamily_nonempty_component S.property))

omit [Fintype V] [Fintype C] in
lemma incidence_count_eq_one {I A : Type*} [Fintype I] [DecidableEq A] (hcard : Fintype.card I = 1)
    (f : I → A) (i : I) : IncidenceMatching.count f (f i) = 1 := by
  have hpos := IncidenceMatching.count_pos f i
  have hle : IncidenceMatching.count f (f i) ≤ Fintype.card I :=
    card_le_card (filter_subset _ _)
  omega

theorem perColourCharge_le_of_one {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hav : c ∈ FX.list v) (hm : (rootNeighbours FX X v c).card = 1) :
    perColourCharge h hca hcb ≤ 5 / 6 := by
  obtain ⟨u, hNX⟩ := card_eq_one.mp hm
  have hNY : rootNeighbours FY Y v c = {u} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hcX : c ≠ X v := by rwa [h.X_root]
  have hcY : c ≠ Y v := by rwa [h.Y_root]
  have havY := (h.root_list_regular_iff c hca hcb).mp hav
  have hn : (rootNeighbours FX X v c).Nonempty := by rw [hNX]; exact singleton_nonempty _
  rw [perColourCharge, if_pos hn, rootCharge_zero_single_neighbour FX X v u c hcX hNX,
    rootCharge_zero_single_neighbour FY Y v u c hcY hNY, zero_add, zero_add]
  unfold offRootCharge
  rw [IncidenceMatching.charge_as_incidence_sum _ _
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)]
  have hcardI : Fintype.card (RootIncidence FX X v c) = 1 := by simpa only [Fintype.card_coe] using hm
  have hcountA := incidence_count_eq_one hcardI (componentOf FX X v c)
  have hcountB := incidence_count_eq_one hcardI (oppositeComponentOf h hca hcb)
  calc
    _ ≤ ∑ _ : RootIncidence FX X v c, (5 / 6 : ℝ) := by
      apply sum_le_sum
      intro i _
      simp only [IncidenceMatching.atIncidence, IncidenceMatching.share,
        hcountA i, hcountB i, Nat.cast_one, div_one]
      exact one_neighbour_box _ _
        (card_pos.mpr (rootFamily_nonempty_component (componentOf FX X v c i).property))
        (card_pos.mpr (rootFamily_nonempty_component (oppositeComponentOf h hca hcb i).property))
        _ _ (residual_nonneg FX X v c hcX _)
        (residual_le_diff_single_neighbour FX X v u c hcX hav hNX _)
        (residual_nonneg FY Y v c hcY _)
        (residual_le_diff_single_neighbour FY Y v u c hcY havY hNY _)
    _ = 5 / 6 := by simp only [univ_eq_attach, sum_const, card_attach, hm, one_smul]

omit [Fintype C] in
lemma largestPiece_of_family_singleton (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hN : (rootNeighbours F X v c).Nonempty)
    (S : Finset V) (hF : rootFamily F X v c = {S}) : largestPiece F X v c = S := by
  simpa only [hF, mem_singleton] using largestPiece_mem F X v c hN

lemma rootCharge_zero_of_family_singleton (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (hN : (rootNeighbours F X v c).Nonempty)
    (S : Finset V) (hF : rootFamily F X v c = {S}) : rootCharge F X v c = 0 := by
  unfold rootCharge
  rw [root_flipSet_card F X v c hc, hF, sum_singleton,
    largestPiece_of_family_singleton F X v c hN S hF]
  push_cast
  ring

lemma rootCharge_le_sixth_two_neighbours (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = {u, w}) :
    rootCharge F X v c ≤ 1 / 6 := by
  have hn : (rootNeighbours F X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  let S := offRootComponent F X v (X v) c u
  let T := offRootComponent F X v (X v) c w
  have hF : rootFamily F X v c = {S, T} := by simp only [rootFamily, hN, image_insert,
      image_singleton, S, T]
  by_cases hST : S = T
  · have hF' : rootFamily F X v c = {S} := by simpa only [hST, mem_singleton,
      insert_eq_of_mem] using hF
    rw [rootCharge_zero_of_family_singleton F X v c hc hn S hF']
    norm_num
  · have hS : S ∈ rootFamily F X v c := by rw [hF]; simp only [mem_insert, mem_singleton, true_or]
    have hT : T ∈ rootFamily F X v c := by rw [hF]; simp only [mem_insert, mem_singleton, or_true]
    have hSpos := card_pos.mpr (rootFamily_nonempty_component hS)
    have hTpos := card_pos.mpr (rootFamily_nonempty_component hT)
    have hsize : (flipSet F.graph X v c).card = 1 + S.card + T.card :=
      root_flipSet_card_two_neighbours F X v u w c hc hN hST
    have hmax := largestPiece_mem F X v c hn
    rw [hF, mem_insert, mem_singleton] at hmax
    have hmin := min_size_root_bound S.card T.card hSpos hTpos
    unfold rootCharge rootRate
    split_ifs
    · rw [hsize]
      push_cast
      rcases hmax with hmax | hmax
      · have hm := largestPiece_max F X v c hn T hT
        rw [hmax] at hm ⊢
        rw [Nat.min_eq_right hm] at hmin
        linarith
      · have hm := largestPiece_max F X v c hn S hS
        rw [hmax] at hm ⊢
        rw [Nat.min_eq_left hm] at hmin
        linarith
    · norm_num

def familyResidualCost (F : HardListInstance V C) (X : V → C) (v : V) (c : C) : ℝ :=
  ∑ S : RootPiece F X v c, (S.val.card : ℝ) * residual F X v c S

omit [Fintype C] in
lemma familyResidualCost_le_two (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hN : rootNeighbours F X v c = {u, w}) :
    familyResidualCost F X v c ≤ 2 := by
  have hcard : Fintype.card (RootPiece F X v c) ≤ 2 := by
    simp only [Fintype.card_coe, rootFamily]
    have hncard : (rootNeighbours F X v c).card ≤ 2 := by
      rw [hN]
      exact (card_insert_le _ _).trans (by simp only [card_singleton, Nat.reduceAdd, Std.le_refl])
    exact card_image_le.trans hncard
  calc
    _ ≤ ∑ _ : RootPiece F X v c, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      exact (mul_le_mul_of_nonneg_left (residual_le_profile F X v c S)
        (Nat.cast_nonneg _)).trans (vigoda_branch_bound S.val.card)
    _ ≤ 2 := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard

lemma familyResidualCost_le_half_of_shared (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hc : c ≠ X v) (huw : u ≠ w)
    (hN : rootNeighbours F X v c = {u, w})
    (hST : offRootComponent F X v (X v) c u = offRootComponent F X v (X v) c w) :
    rootCharge F X v c = 0 ∧ familyResidualCost F X v c ≤ 1 / 2 := by
  let S := offRootComponent F X v (X v) c u
  have hF : rootFamily F X v c = {S} := by simp only [rootFamily, hN, image_insert, hST,
      image_singleton, mem_singleton, insert_eq_of_mem, S]
  have hn : (rootNeighbours F X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  constructor
  · exact rootCharge_zero_of_family_singleton F X v c hc hn S hF
  · have hu : u ∈ rootNeighbours F X v c := by rw [hN]; simp only [mem_insert, mem_singleton,
      true_or]
    have hw : w ∈ rootNeighbours F X v c := by rw [hN]; simp only [mem_insert, mem_singleton,
        or_true]
    have hwS : w ∈ S := by
      change w ∈ offRootComponent F X v (X v) c u
      rw [hST]
      exact self_mem_offRootComponent F X v w (X v) c
    have hsize : 3 ≤ S.card := shared_component_card_ge_three hc.symm
      (mem_rootNeighbours.mp hu).2 (mem_rootNeighbours.mp hw).2 huw hwS
    unfold familyResidualCost
    rw [← Finset.sum_subtype (F := inferInstance) (rootFamily F X v c) (fun _ => Iff.rfl)
      (fun T : Finset V => (T.card : ℝ) * residual F X v c T),
      hF, sum_singleton]
    exact (mul_le_mul_of_nonneg_left (residual_le_profile F X v c S)
      (Nat.cast_nonneg _)).trans (profile_large_component_bound S.card hsize)

end
end ZeroFreeness.RegularColourCharge

end -- module ZeroFreeness.Coupling.Vigoda.RegularColourCharge

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardGlobalRegular =====
section

/-! A single global partial coupling containing all regular-colour plans.
Disjointness is proved for actual output rows and columns, so the finite sum
of increments respects both hard-kernel marginals.
-/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance globalRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

abbrev RegularColour (a b : C) := {c : C // c ≠ a ∧ c ≠ b}

/-- The empty-neighbour colour group matches the two true root recolourings. -/
def singletonRegularPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
  let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost RX SY
    ((hardStep FX X).w RX) ((hardStep FX X).nonneg RX)

/-- The prescribed plan for one actual regular colour, using largest
components selected from the two actual root-neighbour families. -/
def selectedRegularPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  if (rootNeighbours FX X v c).Nonempty then
    regularColourPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)
  else singletonRegularPartial FX FY X Y v c

lemma selectedRegularPartial_ge_common [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤
      (selectedRegularPartial FX FY X Y v c).w U Z := by
  unfold selectedRegularPartial
  split_ifs
  · exact regularColourPartial_ge_common _ _ _ _ _ _ _ _ _ _
  · change _ ≤ _ + if _ then _ else _
    apply le_add_of_nonneg_right
    split_ifs
    · exact le_min ((hardStep FX X).nonneg _)
        (le_min (PartialCoupling.leftResidual_nonneg _ _) (PartialCoupling.rightResidual_nonneg _ _))
    · exact le_rfl

lemma selectedRegularPartial_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (U Z : V → C) (hU : U ∉ regularMoveRows FX X v b c) :
    (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  unfold selectedRegularPartial
  split_ifs with hN
  · have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
    exact regularColourPartial_eq_common_off_rows h hca hcb _ _
      (selectedRepresentative_mem _ _ _ _ hN) (selectedRepresentative_mem _ _ _ _ hNY) U Z hU
  · have hne : U ≠ flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
      intro heq
      exact hU ((mem_regularMoveRows FX X v b c U).mpr (Or.inl heq))
    simp only [singletonRegularPartial, PartialCoupling.matchPointAtMost, PartialCoupling.addPoint,
        hne, false_and, ↓reduceIte, add_zero]

lemma selectedRegularPartial_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (U Z : V → C) (hZ : Z ∉ regularMoveRows FY Y v a c) :
    (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  unfold selectedRegularPartial
  split_ifs with hN
  · have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
    exact regularColourPartial_eq_common_off_cols h hca hcb _ _
      (selectedRepresentative_mem _ _ _ _ hN) (selectedRepresentative_mem _ _ _ _ hNY) U Z hZ
  · have hne : Z ≠ flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
      intro heq
      exact hZ ((mem_regularMoveRows FY Y v a c Z).mpr (Or.inl heq))
    simp only [singletonRegularPartial, PartialCoupling.matchPointAtMost, PartialCoupling.addPoint,
        hne, and_false, ↓reduceIte, add_zero]

/-- Simultaneously combine every regular-colour plan with the common move
matching. All capacities follow from actual row/column disjointness. -/
def globalRegularPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  PartialCoupling.combineDisjoint (hardCommonOffRootPartial FX FY X Y v)
    (fun c : RegularColour a b => selectedRegularPartial FX FY X Y v c.val)
    (fun c : RegularColour a b => regularMoveRows FX X v b c.val)
    (fun c : RegularColour a b => regularMoveRows FY Y v a c.val)
    (fun c => selectedRegularPartial_ge_common FX FY X Y v c.val)
    (fun c => selectedRegularPartial_eq_common_off_rows h c.property.1 c.property.2)
    (fun c => selectedRegularPartial_eq_common_off_cols h c.property.1 c.property.2)
    (fun c d hcd => regularMoveRows_disjoint h c.property.1 c.property.2
      d.property.1 d.property.2 (fun heq => hcd (Subtype.ext heq)))
    (fun c d hcd => regularMoveRows_disjoint h.symm c.property.2 c.property.1
      d.property.2 d.property.1 (fun heq => hcd (Subtype.ext heq)))

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardGlobalRegular

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardGlobalCost =====
section

/-!
# Global cost accounting for the actual hard coupling

The completion charge includes the exact cost of the matched mass and
separate move-size charges on the two unmatched marginals. This charge is
affine in the partial matching matrix, so all local savings survive a
simultaneous global assembly and residual completion.
-/

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

namespace PartialCoupling

variable {S T K : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

/-- Marginal move charges plus the correction for mass already matched. -/
def completionCharge (κ : PartialCoupling μ ν) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ) : ℝ :=
  (∑ x, μ.w x * a x) + (∑ y, ν.w y * b y) +
    κ.cost (fun x y => d x y - a x - b y)

/-- The charge is exactly matched cost plus the two residual-size sums. -/
theorem completionCharge_eq (κ : PartialCoupling μ ν) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ) :
    κ.completionCharge d a b = κ.cost d +
      (∑ x, κ.leftResidual x * a x) + (∑ y, κ.rightResidual y * b y) := by
  have hleft : (∑ x, ∑ y, κ.w x y * a x) = ∑ x, (∑ y, κ.w x y) * a x := by
    simp_rw [Finset.sum_mul]
  have hright : (∑ x, ∑ y, κ.w x y * b y) = ∑ y, (∑ x, κ.w x y) * b y := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  unfold completionCharge cost leftResidual rightResidual
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hleft, hright]
  ring

/-- Product completion preserves every saving recorded in the charge. -/
theorem complete_cost_le_completionCharge (κ : PartialCoupling μ ν)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ)
    (hd : ∀ x y, d x y ≤ a x + b y) :
    κ.complete.cost d ≤ κ.completionCharge d a b := by
  rw [completionCharge_eq]
  exact κ.complete_cost_le_separable d a b hd

/-- Cost is affine under any specified matrix increment. -/
theorem cost_eq_add_of_w_eq (κ κ' : PartialCoupling μ ν) (M : S → T → ℝ)
    (hw : ∀ x y, κ'.w x y = κ.w x y + M x y) (d : S → T → ℝ) :
    κ'.cost d = κ.cost d + ∑ x, ∑ y, M x y * d x y := by
  simp only [cost, hw, add_mul, Finset.sum_add_distrib]

/-- Adding one point has the exact signed gain dictated by that pair. -/
theorem charge_eq_add_point (κ κ' : PartialCoupling μ ν) (x : S) (y : T) (p : ℝ)
    (hw : ∀ u v, κ'.w u v = κ.w u v + if u = x ∧ v = y then p else 0)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    κ'.completionCharge d a b = κ.completionCharge d a b + p * (d x y - a x - b y) := by
  unfold completionCharge
  rw [cost_eq_add_of_w_eq κ κ' _ hw]
  simp only [ite_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero]
  ring

/-- The true incidence matrix contributes the sum of the gains of its
incidences even when several incidences share one pair of output states. -/
theorem charge_matchResidualIncidences [Fintype K]
    (κ : PartialCoupling μ ν) (f : K → S) (g : K → T)
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    (κ.matchResidualIncidences f g).completionCharge d a b =
      κ.completionCharge d a b + ∑ i,
        IncidenceMatching.atIncidence f g κ.leftResidual κ.rightResidual i *
          (d (f i) (g i) - a (f i) - b (g i)) := by
  unfold completionCharge
  rw [cost_eq_add_of_w_eq κ (κ.matchResidualIncidences f g) _ (fun _ _ => rfl),
    IncidenceMatching.matrix_weighted_sum]
  ring

/-- Any finite assembly of increments has exactly the sum of the local
charge increments. The existence and capacities of the assembled plan are
already part of its `PartialCoupling` type. -/
theorem charge_sum_increments [Fintype K]
    (base total : PartialCoupling μ ν) (plans : K → PartialCoupling μ ν)
    (hw : ∀ x y, total.w x y = base.w x y + ∑ k, ((plans k).w x y - base.w x y))
    (d : S → T → ℝ) (a : S → ℝ) (b : T → ℝ) :
    total.completionCharge d a b = base.completionCharge d a b +
      ∑ k, ((plans k).completionCharge d a b - base.completionCharge d a b) := by
  have hcost : total.cost (fun x y => d x y - a x - b y) =
      base.cost (fun x y => d x y - a x - b y) +
      ∑ k, ((plans k).cost (fun x y => d x y - a x - b y) -
        base.cost (fun x y => d x y - a x - b y)) := by
    rw [cost_eq_add_of_w_eq base total _ hw]
    congr 1
    simp only [Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sub_mul, Finset.sum_sub_distrib, cost]
  unfold completionCharge
  rw [hcost, ← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A local matrix change can be accounted for using only its affected
rows and columns. Unchanged residuals outside these sets cancel exactly. -/
theorem charge_localize (base κ : PartialCoupling μ ν)
    (rows : Finset S) (cols : Finset T) (d : S → T → ℝ)
    (a : S → ℝ) (b : T → ℝ)
    (hl : ∀ x, x ∉ rows → κ.leftResidual x = base.leftResidual x)
    (hr : ∀ y, y ∉ cols → κ.rightResidual y = base.rightResidual y) :
    κ.completionCharge d a b - base.completionCharge d a b +
      ((∑ x ∈ rows, base.leftResidual x * a x) +
        ∑ y ∈ cols, base.rightResidual y * b y) =
      κ.cost d - base.cost d + (∑ x ∈ rows, κ.leftResidual x * a x) +
        ∑ y ∈ cols, κ.rightResidual y * b y := by
  have hleft : (∑ x, κ.leftResidual x * a x) - (∑ x, base.leftResidual x * a x) =
      (∑ x ∈ rows, κ.leftResidual x * a x) - ∑ x ∈ rows, base.leftResidual x * a x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ rows)
    intro x _ hx
    rw [hl x hx, sub_self]
  have hright : (∑ y, κ.rightResidual y * b y) - (∑ y, base.rightResidual y * b y) =
      (∑ y ∈ cols, κ.rightResidual y * b y) - ∑ y ∈ cols, base.rightResidual y * b y := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.subset_univ cols)
    intro y _ hy
    rw [hr y hy, sub_self]
  rw [completionCharge_eq, completionCharge_eq]
  linarith

end PartialCoupling

section Hamming

variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardGlobalCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

/-- Signed one-step drift cost. -/
def hamDrift (U Z : V → C) : ℝ := ham U Z - 1

/-- The exact correction to separate move-size charges. -/
def hamDefect (X Y U Z : V → C) : ℝ := ham U Z - 1 - ham X U - ham Y Z

/-- The global completion charge of a partial matching of two hard rows. -/
def hamCompletionCharge {μ ν : FinDist (V → C)} (κ : PartialCoupling μ ν)
    (X Y : V → C) : ℝ :=
  κ.completionCharge hamDrift (ham X) (ham Y)

omit [Fintype C] in
/-- A root-local pair starts at Hamming distance exactly one. -/
theorem rootLocal_ham_one {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) : ham X Y = 1 := by
  have heq : (Finset.univ.filter fun w => X w ≠ Y w) = {v} := by
    ext w
    by_cases hw : w = v
    · subst w
      simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, h.X_root, h.Y_root, h.colours_ne,
          not_false_eq_true, and_self, Finset.mem_singleton]
    · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, h.agree_off_root w hw,
        not_true_eq_false, and_false, Finset.mem_singleton, hw]
  simp only [ham, hamCard, ne_eq, heq, Finset.card_singleton, Nat.cast_one]

omit [Fintype C] in
/-- Separate actual move sizes dominate every possible pair's Hamming drift. -/
theorem hamDrift_le_moves {X Y : V → C} (hXY : ham X Y = 1) (U Z : V → C) :
    hamDrift U Z ≤ ham X U + ham Y Z := by
  have h1 := ham_triangle U X Z
  have h2 := ham_triangle X Y Z
  rw [ham_comm U X] at h1
  rw [hXY] at h2
  unfold hamDrift
  linarith

/-- Averaging signed drift agrees exactly with subtracting one from cost. -/
theorem coupling_hamDrift_cost {μ ν : FinDist (V → C)} (γ : Coupling μ ν) :
    γ.cost hamDrift = γ.cost ham - 1 := by
  unfold Coupling.cost hamDrift
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, γ.sum_row, μ.sum_one]

/-- Cost accounting for the assembled actual regular-colour plan. -/
theorem globalRegular_charge_eq [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (globalRegularPartial h) X Y =
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ∑ c : RegularColour a b,
        (hamCompletionCharge (selectedRegularPartial FX FY X Y v c.val) X Y -
          hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y) := by
  apply PartialCoupling.charge_sum_increments
  intro U Z
  rfl

end Hamming

end

end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardGlobalCost

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRegularRates =====
section

/-! The rates in the scalar colour charges are the probabilities of the
actual root and opposite-side component moves, after scaling by |V||C|. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance regularRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardStep_rootRate [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X) (v : V) (c : C)
    (hc : c ≠ X v) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X v c) (X v) c) =
      rootRate F X v c / ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold rootRate
  split_ifs with ha
  · exact hardStep_component_mass F X v c hc ha
  · rw [hardStep_blocked_component_mass F X hX v c ha, zero_div]

lemma hardStep_opposite_pieceRate [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
      pieceRate FX X v c (offRootComponent FX X v a c u) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hYu : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  unfold pieceRate
  rw [h.X_root]
  split_ifs with ha
  · have hay := (h.offRoot_flipAllowed_iff hca hcb hu).mp ha
    rw [hardStep_component_mass FY Y u a (by rw [hYu]; exact hca.symm) hay,
      h.offRootComponent_eq_opposite_flipSet hcb hu]
  · have hay : ¬ flipAllowed FY (flipSet FY.graph Y u a)
        (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) :=
      fun hh => ha ((h.offRoot_flipAllowed_iff hca hcb hu).mpr hh)
    rw [hardStep_blocked_component_mass FY Y h.properY u a hay, zero_div]

/-- Actual off-root outputs coincide exactly when their off-root pieces do.
This identifies incidence multiplicities with their state-level capacities. -/
lemma opposite_output_eq_iff_piece_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u w : V) (hu : u ∈ rootNeighbours FX X v c) (hw : w ∈ rootNeighbours FX X v c) :
    flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a =
      flipConfiguration Y (flipSet FY.graph Y w a) (Y w) a ↔
    offRootComponent FX X v a c u = offRootComponent FX X v a c w := by
  have huc : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  have hwc : Y w = c := (h.agree_off_root w (rootNeighbour_ne_root hw)).symm.trans
    (mem_rootNeighbours.mp hw).2
  rw [h.offRootComponent_eq_opposite_flipSet hcb hu,
    h.offRootComponent_eq_opposite_flipSet hcb hw]
  constructor
  · intro heq
    ext z
    rw [← flipConfiguration_ne_iff (by rw [huc]; exact hca.symm),
      ← flipConfiguration_ne_iff (by rw [hwc]; exact hca.symm), heq]
  · intro hset
    rw [hset, huc, hwc]

/-- The actual remaining column probability after root matching equals the
paper's off-root residual rate divided by the proposal normalization. -/
theorem selectedRootPartial_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    (regularRootPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
    residual FX X v c (offRootComponent FX X v a c u) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hN : (rootNeighbours FX X v c).Nonempty := ⟨u, hu⟩
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have huStar := selectedRepresentative_mem FX X v c hN
  have hwStar := selectedRepresentative_mem FY Y v c hNY
  rw [regularRootPartial_rightResidual h hca hcb _ _ huStar hwStar,
    regular_piece_common_rightResidual h u hu]
  have hnotroot : flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a ≠
      flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
    intro heq
    have hc := congrFun heq v
    rw [flipConfiguration_of_not_mem (regular_piece_no_root h hcb u hu),
      flipConfiguration_at_start, h.Y_root] at hc
    exact hcb hc.symm
  rw [if_neg hnotroot, sub_zero]
  have hstarset : offRootComponent FX X v a c (selectedRepresentative FX X v c) =
      largestPiece FX X v c := by
    simp only [largestPiece, h.X_root]
  have heq := opposite_output_eq_iff_piece_eq h hca hcb u
    (selectedRepresentative FX X v c) hu huStar
  rw [hstarset] at heq
  simp only [heq]
  rw [hardStep_opposite_pieceRate h hca hcb u hu,
    hardStep_rootRate FX X h.properX v c (by rwa [h.X_root])]
  unfold RegularColourCharge.residual
  by_cases hsame : offRootComponent FX X v a c u = largestPiece FX X v c
  · rw [if_pos hsame, if_pos hsame, sub_div]
  · rw [if_neg hsame, if_neg hsame, sub_zero, sub_zero]

/-- The symmetric true row residual is the other family's scalar residual. -/
theorem selectedRootPartial_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FY Y v c) :
    (regularRootPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)).leftResidual
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b) =
    residual FY Y v c (offRootComponent FY Y v b c u) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := ⟨u, hu⟩
  have hN : (rootNeighbours FX X v c).Nonempty := (h.rootNeighbours_eq hca hcb).symm ▸ hNY
  have huStar := selectedRepresentative_mem FX X v c hN
  have hwStar := selectedRepresentative_mem FY Y v c hNY
  rw [regularRootPartial_leftResidual h hca hcb _ _ huStar hwStar,
    regular_piece_common_leftResidual h u hu]
  have hnotroot : flipConfiguration X (flipSet FX.graph X u b) (X u) b ≠
      flipConfiguration X (flipSet FX.graph X v c) (X v) c := by
    intro heq
    have hc := congrFun heq v
    rw [flipConfiguration_of_not_mem (regular_piece_no_root h.symm hca u hu),
      flipConfiguration_at_start, h.X_root] at hc
    exact hca hc.symm
  rw [if_neg hnotroot, sub_zero]
  have hstarset : offRootComponent FY Y v b c (selectedRepresentative FY Y v c) =
      largestPiece FY Y v c := by
    simp only [largestPiece, h.Y_root]
  have heq := opposite_output_eq_iff_piece_eq h.symm hcb hca u
    (selectedRepresentative FY Y v c) hu hwStar
  rw [hstarset] at heq
  simp only [heq]
  rw [hardStep_opposite_pieceRate h.symm hcb hca u hu,
    hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root])]
  unfold RegularColourCharge.residual
  by_cases hsame : offRootComponent FY Y v b c u = largestPiece FY Y v c
  · rw [if_pos hsame, if_pos hsame, sub_div]
  · rw [if_neg hsame, if_neg hsame, sub_zero, sub_zero]

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRegularRates

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardIncidenceRates =====
section

/-! Exact equality between state-level incidence allocations and the
component-indexed residual masses used in the scalar charge certificate. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance incidenceRatesFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma regularIncidenceRight_count
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.count (regularIncidenceRight FX FY X Y v c)
      (regularIncidenceRight FX FY X Y v c i) =
    IncidenceMatching.count (componentOf FX X v c) (componentOf FX X v c i) := by
  unfold IncidenceMatching.count
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq := opposite_output_eq_iff_piece_eq h hca hcb j.val i.val j.property i.property
  simpa only [regularIncidenceRight, h.X_root, componentOf, Subtype.mk.injEq] using heq

lemma regularIncidenceLeft_count
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.count (regularIncidenceLeft FX X Y v c)
      (regularIncidenceLeft FX X Y v c i) =
    IncidenceMatching.count (oppositeComponentOf h hca hcb) (oppositeComponentOf h hca hcb i) := by
  unfold IncidenceMatching.count
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hj : j.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ j.property
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have heq := opposite_output_eq_iff_piece_eq h.symm hcb hca j.val i.val hj hi
  simpa only [regularIncidenceLeft, h.Y_root, oppositeComponentOf, componentOf, rootIncidenceEquiv,
      Equiv.subtypeEquivRight_apply_coe, Subtype.mk.injEq] using heq

abbrev selectedRootPlan [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) :=
  regularRootPartial FX FY X Y v c
    (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)

lemma regularIncidenceRight_residual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    (selectedRootPlan FX FY X Y v c).rightResidual (regularIncidenceRight FX FY X Y v c i) =
      RegularColourCharge.residual FX X v c (componentOf FX X v c i).val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hr := selectedRootPartial_rightResidual h hca hcb i.val i.property
  simpa only [regularIncidenceRight, componentOf, h.X_root] using hr

lemma regularIncidenceLeft_residual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    (selectedRootPlan FX FY X Y v c).leftResidual (regularIncidenceLeft FX X Y v c i) =
      RegularColourCharge.residual FY Y v c (oppositeComponentOf h hca hcb i).val /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have hr := selectedRootPartial_leftResidual h hca hcb i.val hi
  simpa only [regularIncidenceLeft, oppositeComponentOf, rootIncidenceEquiv,
    componentOf, Equiv.subtypeEquivRight_apply_coe, h.Y_root] using hr

lemma regularIncidenceRight_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.share (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).rightResidual i =
    IncidenceMatching.share (componentOf FX X v c)
      (fun S => RegularColourCharge.residual FX X v c S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold IncidenceMatching.share
  rw [regularIncidenceRight_residual h hca hcb i, regularIncidenceRight_count h hca hcb i]
  simp only [div_eq_mul_inv]
  ring

lemma regularIncidenceLeft_share [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.share (regularIncidenceLeft FX X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual i =
    IncidenceMatching.share (oppositeComponentOf h hca hcb)
      (fun S => RegularColourCharge.residual FY Y v c S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold IncidenceMatching.share
  rw [regularIncidenceLeft_residual h hca hcb i, regularIncidenceLeft_count h hca hcb i]
  simp only [div_eq_mul_inv]
  ring

/-- The exact actual matching mass at each physical incidence agrees with
the scalar allocation, including multiplicities and blocked components. -/
theorem regularIncidence_atIncidence [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    IncidenceMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual
      (selectedRootPlan FX FY X Y v c).rightResidual i =
    IncidenceMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
      (fun S => RegularColourCharge.residual FX X v c S.val)
      (fun S => RegularColourCharge.residual FY Y v c S.val) i /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  unfold IncidenceMatching.atIncidence
  rw [regularIncidenceLeft_share h hca hcb i, regularIncidenceRight_share h hca hcb i,
    min_div_div_right (by positivity), min_comm]

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardIncidenceRates

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardPieceSums =====
section

/-! Exact weighted sums on the actual image of incidence moves, without
counting a component twice when it meets several root neighbours. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance pieceSumsFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma sum_weighted_share_image {J S : Type*} [Fintype J] [Fintype S]
    (f : J → S) (r a : S → ℝ) :
    (∑ i, a (f i) * IncidenceMatching.share f r i) =
      ∑ s ∈ Finset.univ.image f, a s * r s := by
  have hterm (i : J) : a (f i) * IncidenceMatching.share f r i =
      ∑ s ∈ Finset.univ.image f,
        if f i = s then a s * IncidenceMatching.share f r i else 0 := by
    rw [Finset.sum_eq_single (f i)]
    · simp only [↓reduceIte]
    · intro s _ hs
      rw [if_neg (Ne.symm hs)]
    · intro hi
      exact (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hfactor (i : J) :
      (if f i = s then a s * IncidenceMatching.share f r i else 0) =
      a s * (if f i = s then IncidenceMatching.share f r i else 0) := by
    split_ifs <;> simp only [mul_zero]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, IncidenceMatching.sum_share_fibre]
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  have hn : (IncidenceMatching.count f s : ℝ) ≠ 0 := by
    rw [← hi]
    exact_mod_cast (IncidenceMatching.count_pos f i).ne'
  field_simp

lemma regularIncidenceRight_ham
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    ham Y (regularIncidenceRight FX FY X Y v c i) =
      ((componentOf FX X v c i).val.card : ℝ) := by
  have hic : Y i.val = c := (h.agree_off_root i.val (rootNeighbour_ne_root i.property)).symm.trans
    (mem_rootNeighbours.mp i.property).2
  unfold regularIncidenceRight
  rw [h.X_root, ham_comm, ham_flip_eq_card (by rw [hic]; exact hca.symm)]
  have hs := h.offRootComponent_eq_opposite_flipSet hcb i.property
  simpa only [componentOf, h.X_root] using congrArg (fun S : Finset V => (S.card : ℝ)) hs.symm

lemma regularIncidenceLeft_ham
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    ham X (regularIncidenceLeft FX X Y v c i) =
      ((oppositeComponentOf h hca hcb i).val.card : ℝ) := by
  have hi : i.val ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ i.property
  have hic : X i.val = c := (mem_rootNeighbours.mp i.property).2
  unfold regularIncidenceLeft
  rw [h.Y_root, ham_comm, ham_flip_eq_card (by rw [hic]; exact hcb.symm)]
  have hs := h.symm.offRootComponent_eq_opposite_flipSet hca hi
  simpa only [oppositeComponentOf, rootIncidenceEquiv, componentOf,
    Equiv.subtypeEquivRight_apply_coe, h.Y_root] using congrArg (fun S : Finset V => (S.card : ℝ)) hs.symm

/-- Distinct actual Y outputs recover the scalar root-piece size sum. -/
theorem regularIncidenceRight_weightedResidual_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ Z ∈ Finset.univ.image (regularIncidenceRight FX FY X Y v c),
      ham Y Z * (selectedRootPlan FX FY X Y v c).rightResidual Z) =
    (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * RegularColourCharge.residual FX X v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [← sum_weighted_share_image]
  simp_rw [regularIncidenceRight_ham h hca hcb, regularIncidenceRight_share h hca hcb,
    ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  exact IncidenceMatching.sum_weighted_share (componentOf FX X v c)
    (componentOf_surjective FX X v c) (fun S => RegularColourCharge.residual FX X v c S.val)
    (fun S => (S.val.card : ℝ))

/-- The analogous distinct-state sum for X-side off-root outputs. -/
theorem regularIncidenceLeft_weightedResidual_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    (∑ U ∈ Finset.univ.image (regularIncidenceLeft FX X Y v c),
      ham X U * (selectedRootPlan FX FY X Y v c).leftResidual U) =
    (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * RegularColourCharge.residual FY Y v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [← sum_weighted_share_image]
  simp_rw [regularIncidenceLeft_ham h hca hcb, regularIncidenceLeft_share h hca hcb,
    ← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  exact IncidenceMatching.sum_weighted_share (oppositeComponentOf h hca hcb)
    (oppositeComponentOf_surjective h hca hcb) (fun S => RegularColourCharge.residual FY Y v c S.val)
    (fun S => (S.val.card : ℝ))

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardPieceSums

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardSingletonRegular =====
section

/-! The zero-neighbour regular-colour plan is a full, coalescing singleton
match with exactly the negative charge in the scalar certificate. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist
open RootComponentGeometry RegularColourCharge
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C]
local instance singletonRegularFunctionDecEq : DecidableEq (V → C) := Classical.decEq _

lemma root_flipSet_singleton_of_no_neighbours (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = ∅) :
    flipSet F.graph X v c = {v} := by
  rw [root_flipSet_eq F X v c hc]
  simp only [rootFamily, hN, Finset.image_empty, Finset.biUnion_empty, insert_empty_eq]

lemma rootRate_of_no_neighbours (F : HardListInstance V C) (X : V → C)
    (v : V) (c : C) (hc : c ≠ X v) (hN : rootNeighbours F X v c = ∅) :
    rootRate F X v c = if c ∈ F.list v then 1 else 0 := by
  have hallowed := root_flipAllowed_iff F X v c hc
  simp only [rootFamily, hN, Finset.image_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true] at hallowed
  unfold rootRate
  simp only [hallowed]
  rw [root_flipSet_singleton_of_no_neighbours F X v c hc hN, Finset.card_singleton]
  rfl

lemma singleton_regular_coalesces
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    flipConfiguration X (flipSet FX.graph X v c) (X v) c =
      flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  rw [root_flipSet_singleton_of_no_neighbours FX X v c (by rwa [h.X_root]) hN,
    root_flipSet_singleton_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
  funext w
  by_cases hw : w = v
  · subst w
    simp only [flipConfiguration, Finset.mem_singleton, ↓reduceIte]
  · simp only [flipConfiguration, Finset.mem_singleton, hw, ↓reduceIte, h.agree_off_root w hw]

/-- The two actual singleton root moves have identical true transition rates. -/
lemma singleton_regular_mass [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c) =
      (if c ∈ FX.list v then 1 else 0) / ((Fintype.card V : ℝ) * Fintype.card C) ∧
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) =
      (if c ∈ FX.list v then 1 else 0) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  constructor
  · rw [hardStep_rootRate FX X h.properX v c (by rwa [h.X_root]),
      rootRate_of_no_neighbours FX X v c (by rwa [h.X_root]) hN]
  · rw [hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root]),
      rootRate_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
    congr 1
    exact if_congr (h.root_list_regular_iff c hca hcb).symm rfl rfl

/-- The selected plan for a zero-neighbour regular colour matches the full
singleton mass; it does not leave a capacity inequality as an input. -/
theorem singletonRegularPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) (U Z : V → C) :
    let RX := flipConfiguration X (flipSet FX.graph X v c) (X v) c
    let SY := flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c
    (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = RX ∧ Z = SY then
          (if c ∈ FX.list v then 1 else 0) / ((Fintype.card V : ℝ) * Fintype.card C) else 0 := by
  dsimp only
  unfold selectedRegularPartial
  rw [if_neg (by simp only [hN, Finset.not_nonempty_empty, not_false_eq_true])]
  have hm := singleton_regular_mass h hca hcb hN
  have hfull := PartialCoupling.matchPointAtMost_full
    (hardCommonOffRootPartial FX FY X Y v)
    (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
    (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c)
    ((hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v c) (X v) c))
    ((hardStep FX X).nonneg _)
    (by rw [regular_root_common_leftResidual h hca])
    (by rw [regular_root_common_rightResidual h hcb, hm.1, hm.2]) U Z
  change (singletonRegularPartial FX FY X Y v c).w U Z = _
  change (singletonRegularPartial FX FY X Y v c).w U Z = _ at hfull
  rw [hfull, hm.1]

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardSingletonRegular

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardBaselineData =====
section

/-! Residual move-size charges on the actual regular colour blocks. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselineDataConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def regularBaseline (FX FY : HardListInstance V C) (X Y : V → C) (v : V) (c : C) : ℝ :=
  (∑ U ∈ regularMoveRows FX X v (Y v) c,
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
  ∑ Z ∈ regularMoveRows FY Y v (X v) c,
    (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardBaselineData

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRegularCost =====
section

/-! Exact root-match costs and actual incidence savings for regular colours. -/
namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RootComponentGeometry RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRegularCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _
set_option linter.unusedSectionVars false

lemma ham_replaceRoot_eq_one (U : V → C) (v : V) (b : C) (h : U v ≠ b) :
    ham U (replaceRoot U v b) = 1 := by
  have heq : (Finset.univ.filter fun w => U w ≠ replaceRoot U v b w) = {v} := by
    ext w
    by_cases hw : w = v
    · subst w
      simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, replaceRoot_at_root, h,
          not_false_eq_true, and_self, Finset.mem_singleton]
    · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, replaceRoot_off_root U v b w hw,
        not_true_eq_false, and_false, Finset.mem_singleton, hw]
  simp only [ham, hamCard, ne_eq, heq, Finset.card_singleton, Nat.cast_one]

/-- The common plan carries zero signed drift, including all common moves. -/
theorem hardCommon_cost_hamDrift [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (hardCommonOffRootPartial FX FY X Y v).cost hamDrift = 0 := by
  unfold PartialCoupling.cost hardCommonOffRootPartial commonOffRootPartial
  apply Finset.sum_eq_zero
  intro U _
  apply Finset.sum_eq_zero
  intro Z _
  dsimp only
  split_ifs with hp
  · have hne : U v ≠ Y v := by rw [hp.1, h.X_root, h.Y_root]; exact h.colours_ne
    rw [hp.2.2]
    unfold hamDrift
    rw [ham_replaceRoot_eq_one U v (Y v) hne, sub_self, mul_zero]
  · exact zero_mul _

/-- The exact signed drift of the first actual regular root/piece match. -/
theorem regular_root_match_drift
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (u : V) (hu : u ∈ rootNeighbours FX X v c) :
    hamDrift
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
      (flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a) =
      ((flipSet FX.graph X v c).card : ℝ) -
        (offRootComponent FX X v a c u).card - 1 := by
  have hYu : Y u = c := (h.agree_off_root u (rootNeighbour_ne_root hu)).symm.trans
    (mem_rootNeighbours.mp hu).2
  have hswap : flipConfiguration Y (flipSet FY.graph Y u a) (Y u) a =
      flipConfiguration Y (flipSet FY.graph Y u a) a c := by
    rw [hYu]
    apply flipConfiguration_swap_colours hca
    intro w hw
    simpa only [hYu] using colour_eq_of_mem_flipSet hw
  have hsub : flipSet FY.graph Y u a ⊆ flipSet FX.graph X v c := by
    rw [← h.offRootComponent_eq_opposite_flipSet hcb hu]
    apply root_piece_subset_root (by rwa [h.X_root])
    rw [← h.X_root]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hham := root_offRoot_match_ham h.X_root h.Y_root hca.symm hcb.symm
    h.agree_off_root (self_mem_flipSet (G := FX.graph) (X := X) (u := v) (c := c))
    (regular_piece_no_root h hcb u hu) hsub
    (fun w hw => by simpa only [h.X_root] using colour_eq_of_mem_flipSet hw)
  unfold hamDrift
  rw [hswap, h.X_root, hham, ← h.offRootComponent_eq_opposite_flipSet hcb hu]

/-- Every actual incidence match saves at least one against separate moves. -/
theorem regularIncidence_defect_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (i : RootIncidence FX X v c) :
    hamDefect X Y (regularIncidenceLeft FX X Y v c i)
      (regularIncidenceRight FX FY X Y v c i) ≤ -1 := by
  have hXu : X i.val = c := (mem_rootNeighbours.mp i.property).2
  have hYu : Y i.val = c := (h.agree_off_root i.val (rootNeighbour_ne_root i.property)).symm.trans hXu
  have hL : ham X (regularIncidenceLeft FX X Y v c i) =
      ((flipSet FX.graph X i.val (Y v)).card : ℝ) := by
    rw [ham_comm]
    exact ham_flip_eq_card (by rw [h.Y_root, hXu]; exact hcb.symm)
  have hR : ham Y (regularIncidenceRight FX FY X Y v c i) =
      ((flipSet FY.graph Y i.val (X v)).card : ℝ) := by
    rw [ham_comm]
    exact ham_flip_eq_card (by rw [h.X_root, hYu]; exact hca.symm)
  have hb := regularIncidence_ham_drift_le h i
  unfold hamDefect
  rw [hL, hR]
  linarith

/-- All incidence savings in the scalar certificate survive in the true
state-level partial plan, with the exact proposal normalization. -/
theorem regularColour_incidence_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (regularColourPartial FX FY X Y v c
      (selectedRepresentative FX X v c) (selectedRepresentative FY Y v c)) X Y ≤
    hamCompletionCharge (selectedRootPlan FX FY X Y v c) X Y -
      (∑ i, IncidenceMatching.atIncidence (componentOf FX X v c) (oppositeComponentOf h hca hcb)
        (fun S => residual FX X v c S.val) (fun S => residual FY Y v c S.val) i) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hcharge := PartialCoupling.charge_matchResidualIncidences
    (selectedRootPlan FX FY X Y v c) (regularIncidenceLeft FX X Y v c)
    (regularIncidenceRight FX FY X Y v c) hamDrift (ham X) (ham Y)
  change hamCompletionCharge ((selectedRootPlan FX FY X Y v c).matchResidualIncidences
    (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)) X Y ≤ _
  unfold hamCompletionCharge
  rw [hcharge]
  have hsum : (∑ i, IncidenceMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual (selectedRootPlan FX FY X Y v c).rightResidual i *
      hamDefect X Y (regularIncidenceLeft FX X Y v c i) (regularIncidenceRight FX FY X Y v c i)) ≤
    - (∑ i, IncidenceMatching.atIncidence
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual (selectedRootPlan FX FY X Y v c).rightResidual i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hn := IncidenceMatching.atIncidence_nonneg
      (regularIncidenceLeft FX X Y v c) (regularIncidenceRight FX FY X Y v c)
      (selectedRootPlan FX FY X Y v c).leftResidual (selectedRootPlan FX FY X Y v c).rightResidual
      (PartialCoupling.leftResidual_nonneg _) (PartialCoupling.rightResidual_nonneg _) i
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left
      (regularIncidence_defect_le h hca hcb i) hn
  simp_rw [regularIncidence_atIncidence h hca hcb] at hsum
  rw [← Finset.sum_div] at hsum
  change _ + (∑ i, _ * hamDefect X Y _ _) ≤ _
  simp_rw [regularIncidence_atIncidence h hca hcb]
  linarith

/-- The two selected root/piece matches realize precisely the two scalar
root charges, including their true proposal normalization. -/
theorem selectedRootPlan_cost [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan FX FY X Y v c).cost hamDrift =
      (rootCharge FX X v c + rootCharge FY Y v c) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have hcost := PartialCoupling.cost_eq_add_of_w_eq
    (hardCommonOffRootPartial FX FY X Y v) (selectedRootPlan FX FY X Y v c)
    _ (fun U Z => by simpa only [add_assoc] using regularRootPartial_full h hca hcb _ _ hu hw U Z)
    hamDrift
  rw [hardCommon_cost_hamDrift h, zero_add] at hcost
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ite_and] at hcost
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero] at hcost
  rw [hcost, regular_root_match_drift h hca hcb _ hu]
  have hsym := regular_root_match_drift h.symm hcb hca _ hw
  rw [hamDrift, ham_comm] at hsym
  change hamDrift _ _ = _ at hsym
  rw [hsym, hardStep_rootRate FX X h.properX v c (by rwa [h.X_root]),
    hardStep_rootRate FY Y h.properY v c (by rwa [h.Y_root])]
  simp only [rootCharge, largestPiece, h.X_root, h.Y_root]
  ring

lemma regularMoveRows_eq_incidenceLeft
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) :
    regularMoveRows FX X v b c = insert
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
      (Finset.univ.image (regularIncidenceLeft FX X Y v c)) := by
  ext U
  simp only [regularMoveRows, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and, regularIncidenceLeft, h.Y_root]
  constructor
  · rintro (hU | ⟨u, hu, heq⟩)
    · exact Or.inl hU
    · exact Or.inr ⟨⟨u, hu⟩, heq⟩
  · rintro (hU | ⟨i, heq⟩)
    · exact Or.inl hU
    · exact Or.inr ⟨i.val, i.property, heq⟩

lemma regularMoveRows_eq_incidenceRight
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    regularMoveRows FY Y v a c = insert
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c)
      (Finset.univ.image (regularIncidenceRight FX FY X Y v c)) := by
  ext Z
  simp only [regularMoveRows, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and, regularIncidenceRight, h.X_root]
  constructor
  · rintro (hZ | ⟨u, hu, heq⟩)
    · exact Or.inl hZ
    · exact Or.inr ⟨⟨u, (h.rootNeighbours_eq hca hcb).symm ▸ hu⟩, heq⟩
  · rintro (hZ | ⟨i, heq⟩)
    · exact Or.inl hZ
    · exact Or.inr ⟨i.val, (h.rootNeighbours_eq hca hcb) ▸ i.property, heq⟩

lemma selectedRootPlan_root_leftResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan FX FY X Y v c).leftResidual
      (flipConfiguration X (flipSet FX.graph X v c) (X v) c) = 0 := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have hne : flipConfiguration X (flipSet FX.graph X v c) (X v) c ≠
      flipConfiguration X (flipSet FX.graph X (selectedRepresentative FY Y v c) b)
        (X (selectedRepresentative FY Y v c)) b := by
    intro heq
    have hv := congrFun heq v
    rw [flipConfiguration_at_start,
      flipConfiguration_of_not_mem (regular_piece_no_root h.symm hca _ hw), h.X_root] at hv
    exact hca hv
  rw [regularRootPartial_leftResidual h hca hcb _ _ hu hw,
    regular_root_common_leftResidual h hca, if_pos rfl, if_neg hne]
  ring

lemma selectedRootPlan_root_rightResidual [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (selectedRootPlan FX FY X Y v c).rightResidual
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = 0 := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have hne : flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c ≠
      flipConfiguration Y (flipSet FY.graph Y (selectedRepresentative FX X v c) a)
        (Y (selectedRepresentative FX X v c)) a := by
    intro heq
    have hv := congrFun heq v
    rw [flipConfiguration_at_start,
      flipConfiguration_of_not_mem (regular_piece_no_root h hcb _ hu), h.Y_root] at hv
    exact hcb hv
  rw [regularRootPartial_rightResidual h hca hcb _ _ hu hw,
    regular_root_common_rightResidual h hcb, if_neg hne, if_pos rfl]
  ring

theorem selectedRootPlan_rows_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (∑ U ∈ regularMoveRows FX X v b c,
      (selectedRootPlan FX FY X Y v c).leftResidual U * ham X U) =
    (∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * residual FY Y v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularMoveRows_eq_incidenceLeft h]
  have hz := selectedRootPlan_root_leftResidual h hca hcb hN
  by_cases hm : flipConfiguration X (flipSet FX.graph X v c) (X v) c ∈
      Finset.univ.image (regularIncidenceLeft FX X Y v c)
  · rw [Finset.insert_eq_of_mem hm]
    simpa only [mul_comm] using regularIncidenceLeft_weightedResidual_sum h hca hcb
  · rw [Finset.sum_insert hm, hz, zero_mul, zero_add]
    simpa only [mul_comm] using regularIncidenceLeft_weightedResidual_sum h hca hcb

theorem selectedRootPlan_cols_sum [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    (∑ Z ∈ regularMoveRows FY Y v a c,
      (selectedRootPlan FX FY X Y v c).rightResidual Z * ham Y Z) =
    (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * residual FX X v c S.val) /
      ((Fintype.card V : ℝ) * Fintype.card C) := by
  rw [regularMoveRows_eq_incidenceRight h hca hcb]
  have hz := selectedRootPlan_root_rightResidual h hca hcb hN
  by_cases hm : flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c ∈
      Finset.univ.image (regularIncidenceRight FX FY X Y v c)
  · rw [Finset.insert_eq_of_mem hm]
    simpa only [mul_comm] using regularIncidenceRight_weightedResidual_sum h hca hcb
  · rw [Finset.sum_insert hm, hz, zero_mul, zero_add]
    simpa only [mul_comm] using regularIncidenceRight_weightedResidual_sum h hca hcb

/-- The selected root plan's charge increment plus its affected baseline
is exactly the scalar root charges and remaining piece-size charges. -/
theorem selectedRootPlan_local_charge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    hamCompletionCharge (selectedRootPlan FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      (rootCharge FX X v c + rootCharge FY Y v c +
        (∑ S : RootPiece FX X v c, (S.val.card : ℝ) * residual FX X v c S.val) +
        ∑ S : RootPiece FY Y v c, (S.val.card : ℝ) * residual FY Y v c S.val) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : (rootNeighbours FY Y v c).Nonempty := (h.rootNeighbours_eq hca hcb) ▸ hN
  have hu := selectedRepresentative_mem FX X v c hN
  have hw := selectedRepresentative_mem FY Y v c hNY
  have heq := PartialCoupling.charge_localize
    (hardCommonOffRootPartial FX FY X Y v) (selectedRootPlan FX FY X Y v c)
    (regularMoveRows FX X v b c) (regularMoveRows FY Y v a c) hamDrift (ham X) (ham Y)
    (fun U hU => by
      unfold PartialCoupling.leftResidual
      simp_rw [regularRootPartial_eq_common_off_rows h hca hcb _ _ hu hw U _ hU])
    (fun Z hZ => by
      unfold PartialCoupling.rightResidual
      simp_rw [regularRootPartial_eq_common_off_cols h hca hcb _ _ hu hw _ Z hZ])
  unfold hamCompletionCharge
  rw [heq, hardCommon_cost_hamDrift h, sub_zero, selectedRootPlan_cost h hca hcb hN,
    selectedRootPlan_rows_sum h hca hcb hN, selectedRootPlan_cols_sum h hca hcb hN]
  ring

/-- The complete nonempty regular group has at most the paper's exact
per-colour charge, with no supplied capacity or drift hypothesis. -/
theorem regularColour_local_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) ≤
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hb := selectedRootPlan_local_charge h hca hcb hN
  have hs := regularColour_incidence_charge_le h hca hcb
  rw [selectedRegularPartial, if_pos hN]
  simp only [perColourCharge, if_pos hN, offRootCharge, add_div, sub_div]
  simp only [add_div] at hb
  linarith

/-- A colour absent at the neighbours gives the exact negative singleton
charge after its two separate root-move charges are cancelled. -/
theorem singletonColour_local_charge [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : rootNeighbours FX X v c = ∅) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hNY : rootNeighbours FY Y v c = ∅ := (h.rootNeighbours_eq hca hcb).symm.trans hN
  have hL : ham X (flipConfiguration X (flipSet FX.graph X v c) (X v) c) = 1 := by
    rw [ham_comm, ham_flip_eq_card (by rwa [h.X_root]),
      root_flipSet_singleton_of_no_neighbours FX X v c (by rwa [h.X_root]) hN]
    simp only [Finset.card_singleton, Nat.cast_one]
  have hR : ham Y (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = 1 := by
    rw [ham_comm, ham_flip_eq_card (by rwa [h.Y_root]),
      root_flipSet_singleton_of_no_neighbours FY Y v c (by rwa [h.Y_root]) hNY]
    simp only [Finset.card_singleton, Nat.cast_one]
  have hd : hamDrift (flipConfiguration X (flipSet FX.graph X v c) (X v) c)
      (flipConfiguration Y (flipSet FY.graph Y v c) (Y v) c) = -1 := by
    rw [hamDrift, singleton_regular_coalesces h hca hcb hN, ham_self]
    norm_num
  have hc := PartialCoupling.charge_eq_add_point
    (hardCommonOffRootPartial FX FY X Y v) (selectedRegularPartial FX FY X Y v c)
    _ _ _ (singletonRegularPartial_full h hca hcb hN) hamDrift (ham X) (ham Y)
  rw [hd, hL, hR] at hc
  have hm := singleton_regular_mass h hca hcb hN
  simp only [regularMoveRows, hN, hNY, Finset.image_empty, Finset.insert_empty,
    Finset.sum_singleton, regular_root_common_leftResidual h hca,
    regular_root_common_rightResidual h hcb, hL, hR, hm.1, hm.2, mul_one]
  unfold hamCompletionCharge
  rw [hc]
  simp only [perColourCharge, hN, Finset.not_nonempty_empty, if_false, neg_div]
  ring

/-- Every actual selected regular-colour plan satisfies the scalar charge
bound, including colours with no incident neighbour. -/
theorem selectedRegular_local_charge_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      ((∑ U ∈ regularMoveRows FX X v b c,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      ∑ Z ∈ regularMoveRows FY Y v a c,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) ≤
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases hN : (rootNeighbours FX X v c).Nonempty
  · exact regularColour_local_charge_le h hca hcb hN
  · exact (singletonColour_local_charge h hca hcb (Finset.not_nonempty_iff_eq_empty.mp hN)).le

theorem selectedRegular_charge_baseline_le [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    hamCompletionCharge (selectedRegularPartial FX FY X Y v c) X Y -
      hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y +
      regularBaseline FX FY X Y v c ≤
      perColourCharge h hca hcb / ((Fintype.card V : ℝ) * Fintype.card C) := by
  simpa only [regularBaseline, h.X_root, h.Y_root] using
    selectedRegular_local_charge_le h hca hcb

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRegularCost

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardMoveClassification =====
section

/-! Classification of actual positive-mass component moves. -/

namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Every non-holding outcome with positive probability is a feasible
component move of the concrete hard kernel. -/
theorem hardStep_positive_move [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X U : V → C) (hU : U ≠ X)
    (hp : 0 < (hardStep F X).w U) :
    ∃ u c, c ≠ X u ∧
      flipAllowed F (flipSet F.graph X u c)
        (flipConfiguration X (flipSet F.graph X u c) (X u) c) ∧
      U = flipConfiguration X (flipSet F.graph X u c) (X u) c := by
  rw [hardStep_w] at hp
  have hex : ∃ p ∈ (Finset.univ : Finset (V × C)),
      0 < (Fintype.card (V × C) : ℝ)⁻¹ *
        (proposalDistribution F X p.1 p.2).w U := by
    by_contra hn
    push Not at hn
    have hle := Finset.sum_nonpos hn
    linarith
  obtain ⟨⟨u, c⟩, _, hterm⟩ := hex
  have hp' : 0 < (proposalDistribution F X u c).w U :=
    (mul_pos_iff_of_pos_left (by positivity)).mp hterm
  by_cases hc : c = X u
  · simp only [proposalDistribution, hc, ↓reduceIte, FinDist.pure, hU, lt_self_iff_false] at hp'
  · rw [proposalDistribution, if_neg hc, twoPoint_w] at hp'
    simp only [if_neg hU, add_zero] at hp'
    split_ifs at hp' with hout
    · refine ⟨u, c, hc, ?_, hout⟩
      by_contra ha
      simp only [acceptanceProbability, ha, ↓reduceIte, lt_self_iff_false] at hp'
    · exact (lt_irrefl _ hp').elim

/-- A component avoiding the root is precisely the component in the
root-deleted graph. This follows by checking every path prefix. -/
theorem flipSet_eq_offRootComponent_of_not_mem
    (F : HardListInstance V C) (X : V → C) (v u : V) (c : C)
    (hv : v ∉ flipSet F.graph X u c) :
    flipSet F.graph X u c = offRootComponent F X v (X u) c u := by
  have hu : u ≠ v := fun heq => hv (heq ▸ self_mem_flipSet)
  ext w
  simp only [mem_flipSet, mem_offRootComponent]
  constructor
  · intro hp
    induction hp with
    | refl => exact .refl
    | @tail y z hyz hstep ih =>
      have hy : y ≠ v := fun heq => hv (heq ▸ mem_flipSet.mpr hyz)
      have hz : z ≠ v := fun heq => hv (heq ▸ mem_flipSet.mpr (hyz.tail hstep))
      exact ih.tail ⟨hy, hz, hstep⟩
  · intro hp
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep.2.2

/-- A move off-root on both sides has identical component sets. -/
theorem common_component_sets
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) (c : C)
    (hvX : v ∉ flipSet FX.graph X u c) (hvY : v ∉ flipSet FY.graph Y u c) :
    flipSet FX.graph X u c = flipSet FY.graph Y u c := by
  have hu : u ≠ v := fun heq => hvX (heq ▸ self_mem_flipSet)
  rw [flipSet_eq_offRootComponent_of_not_mem FX X v u c hvX,
    flipSet_eq_offRootComponent_of_not_mem FY Y v u c hvY,
    h.offRootComponent_eq, h.agree_off_root u hu]

/-- Every positive-mass move either changes the root, is fully common,
or is an off-root move whose counterpart contains the root. -/
theorem hardStep_move_root_trichotomy [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U : V → C)
    (hU : U ≠ X) (hp : 0 < (hardStep FX X).w U) :
    (∃ c, c ≠ a ∧ U = flipConfiguration X (flipSet FX.graph X v c) (X v) c) ∨
    (∃ u c, c ≠ X u ∧
      flipAllowed FX (flipSet FX.graph X u c)
        (flipConfiguration X (flipSet FX.graph X u c) (X u) c) ∧
      U = flipConfiguration X (flipSet FX.graph X u c) (X u) c ∧
      v ∉ flipSet FX.graph X u c ∧
      (flipSet FX.graph X u c = flipSet FY.graph Y u c ∨
        v ∈ flipSet FY.graph Y u c)) := by
  obtain ⟨u, c, hc, ha, hout⟩ := hardStep_positive_move FX X U hU hp
  by_cases hvX : v ∈ flipSet FX.graph X u c
  · left
    obtain ⟨_, heq⟩ := component_move_from_member FX.graph X u c hc v hvX
    refine ⟨U v, ?_, ?_⟩
    · rw [hout, ← h.X_root]
      exact (flipConfiguration_ne_iff hc v).mpr hvX
    · rw [hout]
      exact heq.symm
  · right
    refine ⟨u, c, hc, ha, hout, hvX, ?_⟩
    by_cases hvY : v ∈ flipSet FY.graph Y u c
    · exact Or.inr hvY
    · exact Or.inl (common_component_sets h u c hvX hvY)

lemma offRootComponent_swap_colours (F : HardListInstance V C) (X : V → C)
    (v u : V) (a b : C) :
    offRootComponent F X v a b u = offRootComponent F X v b a u := by
  have hr : offRootAlternatingAdj F X v a b = offRootAlternatingAdj F X v b a := by
    funext w z
    apply propext
    simp only [offRootAlternatingAdj, alternatingAdj_comm_colours (c₁ := a) (c₂ := b)]
  simp only [offRootComponent, hr]

/-- An off-root component affected by the other root can be represented
by an actual neighbour of that root, proposing the other root colour.
The statement includes the two root-colour groups. -/
theorem affected_component_from_neighbour
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (u : V) (c : C) (hc : c ≠ X u)
    (hvX : v ∉ flipSet FX.graph X u c) (hvY : v ∈ flipSet FY.graph Y u c) :
    ∃ d w, d ≠ b ∧ w ∈ rootNeighbours FY Y v d ∧
      flipConfiguration X (flipSet FX.graph X u c) (X u) c =
        flipConfiguration X (flipSet FX.graph X w b) (X w) b ∧
      v ∉ flipSet FX.graph X w b := by
  have huv : u ≠ v := fun heq => hvX (heq ▸ self_mem_flipSet)
  have hxy := h.agree_off_root u huv
  have hcY : c ≠ Y u := by simpa only [← hxy] using hc
  let Z := flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c
  let d := Z v
  have hdb : d ≠ b := by
    rw [← h.Y_root]
    exact (flipConfiguration_ne_iff hcY v).mpr hvY
  have hneY : Y v ≠ d := by rw [h.Y_root]; exact hdb.symm
  have hpair := proposal_pair_of_changes_root (G := FY.graph) hneY
    (show Z v = d from rfl)
  obtain ⟨hsetY, _⟩ := component_move_from_member FY.graph Y u c hcY v hvY
  have huRoot : u ∈ flipSet FY.graph Y v d := by
    rw [hsetY]
    exact self_mem_flipSet
  obtain ⟨w, hw, huw⟩ :=
    ((mem_root_flipSet_iff (by simpa only [h.Y_root] using hdb)).mp huRoot).resolve_left huv
  have hoff : offRootComponent FX X v (X u) c u =
      offRootComponent FY Y v (Y v) d u := by
    rw [h.offRootComponent_eq, hxy]
    rcases hpair with ⟨hu, hc'⟩ | ⟨hu, hc'⟩
    · rw [hu, hc', h.Y_root]
    · rw [hu, hc', h.Y_root]
      exact offRootComponent_swap_colours FY Y v u d b
  have hpiece : flipSet FX.graph X u c =
      offRootComponent FY Y v (Y v) d w := by
    rw [flipSet_eq_offRootComponent_of_not_mem FX X v u c hvX, hoff]
    exact offRootComponent_eq_of_mem huw
  have hwS : w ∈ flipSet FX.graph X u c := by
    rw [hpiece]
    exact self_mem_offRootComponent FY Y v w (Y v) d
  have hXw : X w = d := (h.agree_off_root w (rootNeighbour_ne_root hw)).trans
    (mem_rootNeighbours.mp hw).2
  have hmoveAtW : flipConfiguration X (flipSet FX.graph X u c) (X u) c w = b := by
    rw [flipConfiguration_of_mem hwS, hxy, hXw]
    rcases hpair with ⟨hu, hc'⟩ | ⟨hu, hc'⟩
    · rw [hu, hc']
      simp only [h.Y_root, hdb, ↓reduceIte]
    · rw [hu, hc']
      simp only [↓reduceIte, h.Y_root]
  obtain ⟨hsetX, hmoveX⟩ := component_move_from_member FX.graph X u c hc w hwS
  rw [hmoveAtW] at hsetX hmoveX
  exact ⟨d, w, hdb, hw, hmoveX.symm, hsetX.symm ▸ hvX⟩

/-- After the common allocation, every positive residual non-holding
row belongs to a root move or to an actual affected-neighbour group.
There is no support-exhaustion assumption in this result. -/
theorem hardCommon_residual_exhaustion [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U : V → C) (hU : U ≠ X)
    (hp : 0 < (hardCommonOffRootPartial FX FY X Y v).leftResidual U) :
    (∃ c, c ≠ a ∧ U = flipConfiguration X (flipSet FX.graph X v c) (X v) c) ∨
    (∃ c u, c ≠ b ∧ u ∈ rootNeighbours FY Y v c ∧
      U = flipConfiguration X (flipSet FX.graph X u b) (X u) b ∧
      v ∉ flipSet FX.graph X u b) := by
  let k := hardCommonOffRootPartial FX FY X Y v
  have hpU : 0 < (hardStep FX X).w U := by
    have hn : 0 ≤ ∑ Z, k.w U Z := Finset.sum_nonneg (fun Z _ => k.nonneg U Z)
    change 0 < (hardStep FX X).w U - ∑ Z, k.w U Z at hp
    linarith
  rcases hardStep_move_root_trichotomy h U hU hpU with hroot | ⟨u, c, hc, ha, hout, hv, hm⟩
  · exact Or.inl hroot
  · rcases hm with hcommon | haffected
    · exfalso
      have hfull := hardCommonOffRoot_component_match h u c hc hcommon hv ha
      have hmass := hardStep_component_mass FX X u c hc ha
      rw [← hmass, ← hout] at hfull
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun Z => k.w U Z) (fun Z _ => k.nonneg U Z)
        (Finset.mem_univ (flipConfiguration Y (flipSet FY.graph Y u c) (Y u) c))
      change k.w U _ = (hardStep FX X).w U at hfull
      rw [hfull] at hle
      change 0 < (hardStep FX X).w U - ∑ Z, k.w U Z at hp
      linarith
    · obtain ⟨d, w, hdb, hw, heq, hvw⟩ :=
        affected_component_from_neighbour h u c hc hv haffected
      exact Or.inr ⟨d, w, hdb, hw, hout.trans heq, hvw⟩

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardMoveClassification

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRootColours =====
section

/-! Actual allocations for the two root-colour groups. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance hardRootColoursColouringDecEq : DecidableEq (V → C) := Classical.decEq _

lemma hardStep_move_mass_le_inv_nq [Nonempty V] [Nonempty C]
    (F : HardListInstance V C) (X : V → C) (hX : F.IsProper X)
    (u : V) (c : C) (hc : c ≠ X u) :
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c) ≤
      1 / ((Fintype.card V : ℝ) * Fintype.card C) := by
  by_cases ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)
  · rw [hardStep_component_mass F X u c hc ha]
    exact div_le_div_of_nonneg_right (vigodaMass_le_one _) (by positivity)
  · rw [hardStep_blocked_component_mass F X hX u c ha]
    positivity

/-- The reserved holding probability pays for a whole root-colour move. -/
theorem root_colour_holding_capacity [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) ≤
      (hardStep FX X).w X := by
  apply (hardStep_move_mass_le_inv_nq FY Y h.properY v a
    (by simpa only [h.Y_root] using h.colours_ne)).trans
  apply le_trans _ (hardStep_holding_mass FX X)
  apply one_div_le_one_div_of_le (by positivity)
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  nlinarith [show 0 ≤ (Fintype.card C : ℝ) by positivity]

def rootColourHoldPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost X SY
    ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

/-- A root-to-holding allocation uses the entire true root-move mass,
with no residual-capacity hypothesis. -/
theorem rootColourHoldPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
    (rootColourHoldPartial FX FY X Y v).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = X ∧ Z = SY then (hardStep FY Y).w SY else 0 := by
  dsimp only [rootColourHoldPartial]
  apply PartialCoupling.matchPointAtMost_full
  · have hr : (hardCommonOffRootPartial FX FY X Y v).leftResidual X =
        (hardStep FX X).w X := by
      simp only [PartialCoupling.leftResidual, hardCommonOffRootPartial,
          commonOffRootPartial_holding_row, Finset.sum_const_zero, sub_zero]
    rw [hr, h.X_root]
    exact root_colour_holding_capacity h
  · rw [h.X_root, regular_root_common_rightResidual h h.colours_ne]

/-- Exact Hamming drift for a root-colour move paired with holding. -/
theorem root_colour_holding_ham
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ham X (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) - 1 =
      ((flipSet FY.graph Y v a).card : ℝ) - 2 := by
  rw [ham_comm X, h.Y_root,
    root_holding_match_ham h.Y_root h.X_root h.colours_ne.symm
      (fun w hw => (h.agree_off_root w hw).symm) self_mem_flipSet
      (fun w hw => by simpa only [h.Y_root] using colour_eq_of_mem_flipSet hw)]
  ring

/-- With one active root neighbour, an opposite component that stays
off-root is exactly the root component with the root removed. -/
theorem root_colour_single_piece
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    flipSet FY.graph Y v a = insert v (flipSet FX.graph X u b) := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hneigh]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  rw [root_flipSet_eq FY Y v a (by simpa only [h.Y_root] using h.colours_ne)]
  have hfamily : rootFamily FY Y v a = {offRootComponent FY Y v (Y v) a u} := by
    simp only [rootFamily, hneigh, Finset.image_singleton]
  rw [hfamily]
  congr 1
  rw [flipSet_eq_offRootComponent_of_not_mem FX X v u b hv,
    h.offRootComponent_eq, hXu, h.Y_root]
  simpa only [Finset.singleton_biUnion, id_eq] using offRootComponent_swap_colours FY Y v u b a

/-- The special one-neighbour root/piece match really coalesces. -/
theorem root_colour_single_coalesces
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    flipConfiguration X (flipSet FX.graph X u b) (X u) b =
      flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hneigh]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  rw [root_colour_single_piece h hneigh hv, hXu, h.Y_root]
  rw [root_offRoot_match_coalesces h.Y_root h.X_root
    (fun w hw => (h.agree_off_root w hw).symm) hv]
  exact flipConfiguration_swap_colours h.colours_ne
    (fun w hw => by simpa only [hXu] using colour_eq_of_mem_flipSet hw)

theorem root_colour_single_allowed_iff
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) ↔
    a ∈ FY.list v ∧ flipAllowed FX (flipSet FX.graph X u b)
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b) := by
  have hroot : flipConfiguration X (flipSet FX.graph X u b) (X u) b v = a := by
    rw [flipConfiguration_of_not_mem hv, h.X_root]
  rw [← root_colour_single_coalesces h hneigh hv, root_colour_single_piece h hneigh hv]
  constructor
  · intro ha
    refine ⟨by simpa only [hroot] using ha v (Finset.mem_insert_self _ _), ?_⟩
    intro w hw
    have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
    rw [h.offRoot_list_eq w hwv]
    exact ha w (Finset.mem_insert_of_mem hw)
  · rintro ⟨hr, hs⟩ w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rwa [hroot]
    · have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
      rw [← h.offRoot_list_eq w hwv]
      exact hs w hw

/-- The one-neighbour root/piece allocation has enough genuine component
mass on the opposite side. -/
theorem root_colour_single_capacity [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) :
    (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) ≤
      (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X u b) (X u) b) := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hneigh]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  by_cases ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a)
  · have hb := ((root_colour_single_allowed_iff h hneigh hv).mp ha).2
    rw [hardStep_component_mass FY Y v a (by simpa only [h.Y_root] using h.colours_ne) ha,
      hardStep_component_mass FX X u b (by simpa only [hXu] using h.colours_ne.symm) hb]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply VigodaArithmetic.profile_antitone _ _ flipSet_card_pos
    rw [root_colour_single_piece h hneigh hv]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  · rw [hardStep_blocked_component_mass FY Y h.properY v a ha]
    exact (hardStep FX X).nonneg _

def rootColourPiecePartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v u : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  let CX := flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost CX SY
    ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

theorem rootColourPiecePartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hneigh : rootNeighbours FY Y v a = {u})
    (hv : v ∉ flipSet FX.graph X u b) (U Z : V → C) :
    let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
    let CX := flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
    (rootColourPiecePartial FX FY X Y v u).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = CX ∧ Z = SY then (hardStep FY Y).w SY else 0 := by
  dsimp only [rootColourPiecePartial]
  apply PartialCoupling.matchPointAtMost_full
  · rw [h.Y_root, h.X_root, regular_piece_common_leftResidual h u
      (by rw [hneigh]; simp only [Finset.mem_singleton])]
    simpa only [h.Y_root] using root_colour_single_capacity h hneigh hv
  · rw [h.X_root, regular_root_common_rightResidual h h.colours_ne]

def rootColourCanPair (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : Prop :=
  ∃ u, rootNeighbours FY Y v (X v) = {u} ∧ v ∉ flipSet FX.graph X u (Y v)

def rootColourPartner (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : V → C :=
  if hp : rootColourCanPair FX FY X Y v then
    let u := hp.choose
    flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)
  else X

def rootColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardCommonOffRootPartial FX FY X Y v).matchPointAtMost
    (rootColourPartner FX FY X Y v) SY ((hardStep FY Y).w SY) ((hardStep FY Y).nonneg SY)

/-- The actual prescribed root-colour rule chooses coalescence in the
one-neighbour off-root case and holding in every other case. -/
theorem rootColourPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
    (rootColourPartial FX FY X Y v).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = rootColourPartner FX FY X Y v ∧ Z = SY
          then (hardStep FY Y).w SY else 0 := by
  by_cases hp : rootColourCanPair FX FY X Y v
  · have hs := hp.choose_spec
    have hn : rootNeighbours FY Y v a = {hp.choose} := by
      simpa only [h.X_root] using hs.1
    have hv : v ∉ flipSet FX.graph X hp.choose b := by
      simpa only [h.Y_root] using hs.2
    simpa only [rootColourPartial, rootColourPartner, dif_pos hp, rootColourPiecePartial]
      using rootColourPiecePartial_full h hn hv U Z
  · simpa only [rootColourPartial, rootColourPartner, dif_neg hp, rootColourHoldPartial]
      using rootColourHoldPartial_full h U Z

omit [Fintype C] in
lemma rootColourPartner_of_single
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b) :
    rootColourPartner FX FY X Y v =
      flipConfiguration X (flipSet FX.graph X u b) (X u) b := by
  have hp : rootColourCanPair FX FY X Y v :=
    ⟨u, by simpa only [h.X_root] using hn, by simpa only [h.Y_root] using hv⟩
  have hu : hp.choose = u := by
    have hc : rootNeighbours FY Y v a = {hp.choose} := by
      simpa only [h.X_root] using hp.choose_spec.1
    exact Finset.singleton_inj.mp (hc.symm.trans hn)
  unfold rootColourPartner
  rw [dif_pos hp]
  change flipConfiguration X (flipSet FX.graph X hp.choose (Y v)) (X hp.choose) (Y v) = _
  rw [hu, h.Y_root]

lemma rootColourPartner_root
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} :
    rootColourPartner FX FY X Y v v = X v := by
  unfold rootColourPartner
  split_ifs with hp
  · exact flipConfiguration_of_not_mem hp.choose_spec.2
  · rfl

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRootColours

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRootColourSeparation =====
section

/-! Both prescribed root-colour plans and all regular-colour plans fit in
one actual partial coupling. The row/column separation is proved on their
concrete output colourings. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]
local instance : DecidableEq (V → C) := Classical.decEq _

def PartialCoupling.transpose {S T : Type*} [Fintype S] [Fintype T]
    {μ : FinDist S} {ν : FinDist T} (κ : PartialCoupling μ ν) : PartialCoupling ν μ where
  w y x := κ.w x y
  nonneg y x := κ.nonneg x y
  row_le := κ.col_le
  col_le := κ.row_le

lemma common_condition_reverse (X Y U Z : V → C) (v : V)
    (hagree : ∀ w, w ≠ v → X w = Y w)
    (hm : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)) :
    Z v = Y v ∧ Z ≠ Y ∧ U = replaceRoot Z v (X v) := by
  have hinv : U = replaceRoot Z v (X v) := by
    rw [hm.2.2, replaceRoot_inverse U v (X v) (Y v) hm.1]
  refine ⟨by rw [hm.2.2, replaceRoot_at_root], ?_, hinv⟩
  intro hZY
  apply hm.2.1
  rw [hinv, hZY]
  exact replaceRoot_eq_of_agree_off_root Y X v (fun w hw => (hagree w hw).symm)

lemma hardCommonOffRoot_transpose_w [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (hardCommonOffRootPartial FY FX Y X v).w Z U =
      (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hi : (Z v = Y v ∧ Z ≠ Y ∧ U = replaceRoot Z v (X v)) ↔
      (U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)) :=
    ⟨common_condition_reverse Y X Z U v (fun w hw => (h.agree_off_root w hw).symm),
      common_condition_reverse X Y U Z v h.agree_off_root⟩
  simp only [hardCommonOffRootPartial, commonOffRootPartial, hi, min_comm]
  split_ifs <;> rfl

def reverseRootColourPartial [Nonempty V] [Nonempty C]
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  (rootColourPartial FY FX Y X v).transpose

theorem reverseRootColourPartial_full [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (reverseRootColourPartial FX FY X Y v).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z +
        if U = flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∧
          Z = rootColourPartner FY FX Y X v
        then (hardStep FX X).w U else 0 := by
  change (rootColourPartial FY FX Y X v).w Z U = _
  rw [rootColourPartial_full h.symm, hardCommonOffRoot_transpose_w h]
  congr 1
  by_cases hc : U = flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∧
      Z = rootColourPartner FY FX Y X v
  · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩, hc.1]
  · rw [if_neg hc, if_neg (fun hh => hc ⟨hh.2, hh.1⟩)]

lemma rootColourPartner_not_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    rootColourPartner FX FY X Y v ∉ regularMoveRows FX X v b c := by
  intro hm
  rcases (mem_regularMoveRows FX X v b c _).mp hm with heq | ⟨w, hw, heq⟩
  · have hr := congrFun heq v
    rw [rootColourPartner_root, flipConfiguration_at_start, h.X_root] at hr
    exact hca hr.symm
  · by_cases hp : rootColourCanPair FX FY X Y v
    · have hu := hp.choose_spec
      have hn : rootNeighbours FY Y v a = {hp.choose} := by simpa only [h.X_root] using hu.1
      have huN : hp.choose ∈ rootNeighbours FY Y v a := hn.symm ▸ Finset.mem_singleton_self _
      have hXu : X hp.choose = a := (h.agree_off_root _ (rootNeighbour_ne_root huN)).trans
        (mem_rootNeighbours.mp huN).2
      have heq' : flipConfiguration X (flipSet FX.graph X hp.choose b) (X hp.choose) b =
          flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
        simpa only [rootColourPartner, dif_pos hp, h.Y_root] using heq
      exact hca (component_move_colour_unique FX.graph X hp.choose w b a c hXu
        (mem_rootNeighbours.mp hw).2 h.colours_ne heq').symm
    · have heq' : X = flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
        simpa only [rootColourPartner, dif_neg hp] using heq
      have hc := congrFun heq' w
      rw [flipConfiguration_at_start, (mem_rootNeighbours.mp hw).2] at hc
      exact hcb hc

lemma oppositeRootMove_not_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    flipConfiguration X (flipSet FX.graph X v b) (X v) b ∉ regularMoveRows FX X v b c := by
  intro hm
  rcases (mem_regularMoveRows FX X v b c _).mp hm with heq | ⟨w, hw, heq⟩
  · have hr := congrFun heq v
    simp only [flipConfiguration_at_start] at hr
    exact hcb hr.symm
  · have hwY : w ∈ rootNeighbours FY Y v c := (h.rootNeighbours_eq hca hcb) ▸ hw
    have hnot := regular_piece_no_root h.symm hca w hwY
    have hr := congrFun heq v
    rw [flipConfiguration_at_start, flipConfiguration_of_not_mem hnot, h.X_root] at hr
    exact h.colours_ne hr.symm

def allRegularRows (F : HardListInstance V C) (X : V → C) (v : V) (a b : C) : Finset (V → C) :=
  Finset.univ.biUnion fun c : RegularColour a b => regularMoveRows F X v b c.val

lemma rootColourPartner_not_allRegular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootColourPartner FX FY X Y v ∉ allRegularRows FX X v a b := by
  simp only [allRegularRows, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
  intro c
  exact rootColourPartner_not_regular h c.property.1 c.property.2

lemma oppositeRootMove_not_allRegular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    flipConfiguration X (flipSet FX.graph X v b) (X v) b ∉ allRegularRows FX X v a b := by
  simp only [allRegularRows, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
  intro c
  exact oppositeRootMove_not_regular h c.property.1 c.property.2

lemma globalRegularPartial_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (globalRegularPartial h).w U Z := by
  change _ ≤ _ + ∑ c : RegularColour a b, _
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun c _ => sub_nonneg.mpr (selectedRegularPartial_ge_common FX FY X Y v c U Z)

lemma globalRegularPartial_eq_common_off_allRows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C)
    (hU : U ∉ allRegularRows FX X v a b) :
    (globalRegularPartial h).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hz (c : RegularColour a b) : (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z :=
    selectedRegularPartial_eq_common_off_rows h c.property.1 c.property.2 U Z
      (fun hm => hU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩))
  change _ + (∑ c : RegularColour a b, _) = _
  simp only [hz, sub_self, Finset.sum_const_zero, add_zero]

lemma globalRegularPartial_eq_common_off_allCols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C)
    (hZ : Z ∉ allRegularRows FY Y v b a) :
    (globalRegularPartial h).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  have hz (c : RegularColour a b) : (selectedRegularPartial FX FY X Y v c).w U Z =
      (hardCommonOffRootPartial FX FY X Y v).w U Z :=
    selectedRegularPartial_eq_common_off_cols h c.property.1 c.property.2 U Z
      (fun hm => hZ (Finset.mem_biUnion.mpr
        ⟨⟨c.val, c.property.2, c.property.1⟩, Finset.mem_univ _, hm⟩))
  change _ + (∑ c : RegularColour a b, _) = _
  simp only [hz, sub_self, Finset.sum_const_zero, add_zero]

def fullColourPlans [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : Fin 3 → PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  ![globalRegularPartial h, rootColourPartial FX FY X Y v, reverseRootColourPartial FX FY X Y v]

def fullColourRows {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (_h : RootLocalPair FX FY X Y v a b) : Fin 3 → Finset (V → C) :=
  ![allRegularRows FX X v a b, {rootColourPartner FX FY X Y v},
    {flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)}]

def fullColourCols {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (_h : RootLocalPair FX FY X Y v a b) : Fin 3 → Finset (V → C) :=
  ![allRegularRows FY Y v b a,
    {flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)}, {rootColourPartner FY FX Y X v}]

lemma fullColourPlans_ge_common [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (k : Fin 3) (U Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).w U Z ≤ (fullColourPlans h k).w U Z := by
  fin_cases k
  · exact globalRegularPartial_ge_common h U Z
  · change _ ≤ (rootColourPartial FX FY X Y v).w U Z
    rw [rootColourPartial_full h]
    apply le_add_of_nonneg_right
    split_ifs
    · exact (hardStep FY Y).nonneg _
    · exact le_rfl
  · change _ ≤ (reverseRootColourPartial FX FY X Y v).w U Z
    rw [reverseRootColourPartial_full h]
    apply le_add_of_nonneg_right
    split_ifs
    · exact (hardStep FX X).nonneg _
    · exact le_rfl

lemma fullColourPlans_eq_common_off_rows [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (k : Fin 3) (U Z : V → C)
    (hU : U ∉ fullColourRows h k) :
    (fullColourPlans h k).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  fin_cases k
  · exact globalRegularPartial_eq_common_off_allRows h U Z hU
  · have hne : U ≠ rootColourPartner FX FY X Y v := by simpa only [ne_eq, fullColourRows,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.mem_singleton] using hU
    change (rootColourPartial FX FY X Y v).w U Z = _
    rw [rootColourPartial_full h]
    simp only [hne, false_and, ↓reduceIte, add_zero]
  · have hne : U ≠ flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) := by
      simpa only [ne_eq, fullColourRows, Fin.reduceFinMk, Matrix.cons_val,
          Finset.mem_singleton] using hU
    change (reverseRootColourPartial FX FY X Y v).w U Z = _
    rw [reverseRootColourPartial_full h]
    simp only [hne, false_and, ↓reduceIte, add_zero]

lemma fullColourPlans_eq_common_off_cols [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (k : Fin 3) (U Z : V → C)
    (hZ : Z ∉ fullColourCols h k) :
    (fullColourPlans h k).w U Z = (hardCommonOffRootPartial FX FY X Y v).w U Z := by
  fin_cases k
  · exact globalRegularPartial_eq_common_off_allCols h U Z hZ
  · have hne : Z ≠ flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v) := by
      simpa only [ne_eq, fullColourCols, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, Finset.mem_singleton] using hZ
    change (rootColourPartial FX FY X Y v).w U Z = _
    rw [rootColourPartial_full h]
    simp only [hne, and_false, ↓reduceIte, add_zero]
  · have hne : Z ≠ rootColourPartner FY FX Y X v := by simpa only [ne_eq, fullColourCols,
      Fin.reduceFinMk, Matrix.cons_val, Finset.mem_singleton] using hZ
    change (reverseRootColourPartial FX FY X Y v).w U Z = _
    rw [reverseRootColourPartial_full h]
    simp only [hne, and_false, ↓reduceIte, add_zero]

lemma fullColourRows_disjoint {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (k l : Fin 3) (hkl : k ≠ l) :
    Disjoint (fullColourRows h k) (fullColourRows h l) := by
  have h0 := rootColourPartner_not_allRegular h
  have h1 := oppositeRootMove_not_allRegular h
  have h01 : rootColourPartner FX FY X Y v ≠
      flipConfiguration X (flipSet FX.graph X v b) (X v) b := by
    intro heq
    have hr := congrFun heq v
    rw [rootColourPartner_root, flipConfiguration_at_start, h.X_root] at hr
    exact h.colours_ne hr
  fin_cases k <;> fin_cases l <;> norm_num at hkl
  all_goals simp only [fullColourRows, h.Y_root, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Finset.disjoint_singleton_right, h0, not_false_eq_true,
      Fin.reduceFinMk, Matrix.cons_val, h1, Finset.disjoint_singleton_left, Finset.mem_singleton,
      h01, Ne.symm h01]

lemma fullColourCols_disjoint {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (k l : Fin 3) (hkl : k ≠ l) :
    Disjoint (fullColourCols h k) (fullColourCols h l) := by
  have h0 := oppositeRootMove_not_allRegular h.symm
  have h1 := rootColourPartner_not_allRegular h.symm
  have h01 : flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a ≠
      rootColourPartner FY FX Y X v := by
    intro heq
    have hr := congrFun heq v
    rw [flipConfiguration_at_start, rootColourPartner_root, h.Y_root] at hr
    exact h.colours_ne hr
  fin_cases k <;> fin_cases l <;> norm_num at hkl
  all_goals simp only [fullColourCols, h.X_root, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Finset.disjoint_singleton_right, h0, not_false_eq_true,
      Fin.reduceFinMk, Matrix.cons_val, h1, Finset.disjoint_singleton_left, Finset.mem_singleton,
      h01, Ne.symm h01]

/-- All regular and both root-colour allocations coexist inside the actual
hard transition marginals. No capacity or support hypothesis is supplied. -/
def fullHardPartial [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : PartialCoupling (hardStep FX X) (hardStep FY Y) :=
  PartialCoupling.combineDisjoint (hardCommonOffRootPartial FX FY X Y v)
    (fullColourPlans h) (fullColourRows h) (fullColourCols h)
    (fullColourPlans_ge_common h) (fullColourPlans_eq_common_off_rows h)
    (fullColourPlans_eq_common_off_cols h) (fullColourRows_disjoint h) (fullColourCols_disjoint h)

def fullHardCoupling [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) : Coupling (hardStep FX X) (hardStep FY Y) :=
  (fullHardPartial h).complete

theorem fullHardPartial_w [Nonempty V] [Nonempty C]
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U Z : V → C) :
    (fullHardPartial h).w U Z = (globalRegularPartial h).w U Z +
      (if U = rootColourPartner FX FY X Y v ∧
          Z = flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
        then (hardStep FY Y).w Z else 0) +
      (if U = flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∧
          Z = rootColourPartner FY FX Y X v
        then (hardStep FX X).w U else 0) := by
  simp only [fullHardPartial, PartialCoupling.combineDisjoint]
  simp only [Fin.sum_univ_succ, fullColourPlans, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  rw [rootColourPartial_full h, reverseRootColourPartial_full h]
  by_cases hz : Z = flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  · rw [hz]
    ring
  · simp only [hz, and_false, if_false]
    ring

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRootColourSeparation

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.RootColourCharge =====
section

/-! Root-colour charges computed from the actual hard transition laws. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance rootColourChargeColouringDecEq : DecidableEq (V → C) := Classical.decEq _

def scaledMoveMass (F : HardListInstance V C) (X : V → C) (u : V) (c : C) : ℝ :=
  ((Fintype.card V : ℝ) * Fintype.card C) *
    (hardStep F X).w (flipConfiguration X (flipSet F.graph X u c) (X u) c)

lemma scaledMoveMass_of_allowed (F : HardListInstance V C) (X : V → C)
    (u : V) (c : C) (hc : c ≠ X u)
    (ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    scaledMoveMass F X u c = vigodaMass (flipSet F.graph X u c).card := by
  unfold scaledMoveMass
  rw [hardStep_component_mass F X u c hc ha]
  field_simp

lemma scaledMoveMass_of_blocked (F : HardListInstance V C) (X : V → C)
    (hX : F.IsProper X) (u : V) (c : C)
    (ha : ¬ flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)) :
    scaledMoveMass F X u c = 0 := by
  simp only [scaledMoveMass, hardStep_blocked_component_mass F X hX u c ha, mul_zero]

lemma scaledMoveMass_size_bound (F : HardListInstance V C) (X : V → C)
    (hX : F.IsProper X) (u : V) (c : C) (hc : c ≠ X u) :
    ((flipSet F.graph X u c).card : ℝ) * scaledMoveMass F X u c ≤ 1 := by
  by_cases ha : flipAllowed F (flipSet F.graph X u c)
      (flipConfiguration X (flipSet F.graph X u c) (X u) c)
  · rw [scaledMoveMass_of_allowed F X u c hc ha]
    exact vigoda_branch_bound _
  · rw [scaledMoveMass_of_blocked F X hX u c ha]
    norm_num

lemma root_colour_holding_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (ham X (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) - 1) *
      scaledMoveMass FY Y v a ≤ 4 / 21 := by
  rw [root_colour_holding_ham h]
  by_cases ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a)
  · rw [scaledMoveMass_of_allowed FY Y v a
      (by simpa only [h.Y_root] using h.colours_ne) ha]
    exact vigoda_central_bound _
  · rw [scaledMoveMass_of_blocked FY Y h.properY v a ha]
    norm_num

/-- Exact-profile charge for the special coalescing root/piece match.
Both feasibility bits are obtained from the real list tests. -/
theorem root_colour_single_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b)
    (hl : a ∈ FY.list v) :
    ((flipSet FX.graph X u b).card : ℝ) * scaledMoveMass FX X u b -
      (((flipSet FX.graph X u b).card : ℝ) + 1) * scaledMoveMass FY Y v a ≤ 8 / 21 := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hn]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  have hcard : (flipSet FY.graph Y v a).card = (flipSet FX.graph X u b).card + 1 := by
    rw [root_colour_single_piece h hn hv, Finset.card_insert_of_notMem hv]
  by_cases ha : flipAllowed FX (flipSet FX.graph X u b)
      (flipConfiguration X (flipSet FX.graph X u b) (X u) b)
  · have hb := (root_colour_single_allowed_iff h hn hv).mpr ⟨hl, ha⟩
    rw [scaledMoveMass_of_allowed FX X u b (by simpa only [hXu] using h.colours_ne.symm) ha,
      scaledMoveMass_of_allowed FY Y v a (by simpa only [h.Y_root] using h.colours_ne) hb,
      hcard]
    simpa only [Nat.cast_add, Nat.cast_one] using
      VigodaArithmetic.root_colour_one_neighbour_bound (flipSet FX.graph X u b).card
  · have hb : ¬ flipAllowed FY (flipSet FY.graph Y v a)
        (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) :=
      fun hh => ha ((root_colour_single_allowed_iff h hn hv).mp hh).2
    rw [scaledMoveMass_of_blocked FX X h.properX u b ha,
      scaledMoveMass_of_blocked FY Y h.properY v a hb]
    norm_num

/-- Distinct affected off-root outputs in the first root-colour group. -/
def rootColourOffRows (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    Finset (V → C) :=
  ((rootNeighbours FY Y v (X v)).image
    (fun u => flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v))).filter
      (fun U => U v = X v)

def rootColourOffCharge (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  ∑ U ∈ rootColourOffRows FX FY X Y v,
    ham X U * (((Fintype.card V : ℝ) * Fintype.card C) * (hardStep FX X).w U)

/-- Size charges on the unmatched off-root moves, plus the actual root
match drift, minus the consumed partner's size charge. -/
def rootColourCharge (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  let P := rootColourPartner FX FY X Y v
  rootColourOffCharge FX FY X Y v +
    (ham P SY - 1 - ham X P) * scaledMoveMass FY Y v (X v)

lemma rootColourOffCharge_le_degree
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootColourOffCharge FX FY X Y v ≤ (rootNeighbours FY Y v a).card := by
  have hterm (U : V → C) (hU : U ∈ rootColourOffRows FX FY X Y v) :
      ham X U * (((Fintype.card V : ℝ) * Fintype.card C) * (hardStep FX X).w U) ≤ 1 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
    have huv : u ≠ v := rootNeighbour_ne_root hu
    have hXu : X u = a := (h.agree_off_root u huv).trans
      ((mem_rootNeighbours.mp hu).2.trans h.X_root)
    have hc : Y v ≠ X u := by rw [h.Y_root, hXu]; exact h.colours_ne.symm
    rw [ham_comm X, ham_flip_eq_card hc]
    exact scaledMoveMass_size_bound FX X h.properX u (Y v) hc
  calc
    rootColourOffCharge FX FY X Y v ≤ ∑ _U ∈ rootColourOffRows FX FY X Y v, (1 : ℝ) :=
      Finset.sum_le_sum (fun U hU => hterm U hU)
    _ = (rootColourOffRows FX FY X Y v).card := by simp only [Finset.sum_const, nsmul_eq_mul,
        mul_one]
    _ ≤ (rootNeighbours FY Y v a).card := by
      apply Nat.cast_le.mpr
      exact (Finset.card_filter_le _ _).trans (by
        simpa only [h.X_root] using Finset.card_image_le
          (s := rootNeighbours FY Y v (X v))
          (f := fun u => flipConfiguration X (flipSet FX.graph X u (Y v)) (X u) (Y v)))

omit [Fintype C] [Nonempty V] [Nonempty C] in
lemma rootColourPartner_of_card_ne_one
    (FX FY : HardListInstance V C) (X Y : V → C) (v : V)
    (hn : (rootNeighbours FY Y v (X v)).card ≠ 1) :
    rootColourPartner FX FY X Y v = X := by
  apply dif_neg
  intro hp
  apply hn
  have hc := congrArg Finset.card hp.choose_spec.1
  exact hc.trans (Finset.card_singleton _)

omit [Nonempty V] [Nonempty C] in
lemma rootColourOffRows_single
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b) :
    rootColourOffRows FX FY X Y v =
      {flipConfiguration X (flipSet FX.graph X u b) (X u) b} := by
  have hp : flipConfiguration X (flipSet FX.graph X u b) (X u) b v = X v :=
    flipConfiguration_of_not_mem hv
  simp only [rootColourOffRows, h.X_root, hn, h.Y_root, Finset.image_singleton,
    Finset.filter_singleton, show flipConfiguration X (flipSet FX.graph X u b) (X u) b v = a
      from hp.trans h.X_root, if_true]

omit [Nonempty V] [Nonempty C] in
lemma rootColourOffRows_single_shared
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∈ flipSet FX.graph X u b) :
    rootColourOffRows FX FY X Y v = ∅ := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hn]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  have hp : flipConfiguration X (flipSet FX.graph X u b) (X u) b v ≠ a := by
    rw [← h.X_root]
    exact (flipConfiguration_ne_iff (by simpa only [hXu] using h.colours_ne.symm) v).mpr hv
  simp only [rootColourOffRows, h.X_root, hn, h.Y_root, Finset.image_singleton,
    Finset.filter_singleton, if_neg hp]

omit [Fintype C] [Nonempty V] [Nonempty C] in
lemma rootColourPartner_single_shared
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∈ flipSet FX.graph X u b) :
    rootColourPartner FX FY X Y v = X := by
  apply dif_neg
  rintro ⟨w, hw, hnot⟩
  have hw' : rootNeighbours FY Y v a = {w} := by simpa only [h.X_root] using hw
  have huw : u = w := Finset.singleton_inj.mp (hn.symm.trans hw')
  apply hnot
  simpa only [← huw, h.Y_root] using hv

lemma rootColourCharge_single_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∉ flipSet FX.graph X u b)
    (hl : a ∈ FY.list v) : rootColourCharge FX FY X Y v ≤ 8 / 21 := by
  have hu : u ∈ rootNeighbours FY Y v a := by rw [hn]; simp only [Finset.mem_singleton]
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    (mem_rootNeighbours.mp hu).2
  have hc : b ≠ X u := by rw [hXu]; exact h.colours_ne.symm
  simp only [rootColourCharge, rootColourOffCharge, rootColourOffRows_single h hn hv,
    Finset.sum_singleton, rootColourPartner_of_single h hn hv, h.X_root]
  rw [← root_colour_single_coalesces h hn hv, ham_self, ham_comm X, ham_flip_eq_card hc]
  change (↑(flipSet FX.graph X u b).card) * scaledMoveMass FX X u b +
      (0 - 1 - ↑(flipSet FX.graph X u b).card) * scaledMoveMass FY Y v a ≤ _
  have hb := root_colour_single_charge_le h hn hv hl
  linarith

lemma rootColourCharge_single_shared_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v u : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = {u}) (hv : v ∈ flipSet FX.graph X u b) :
    rootColourCharge FX FY X Y v ≤ 4 / 21 := by
  simpa only [rootColourCharge, rootColourOffCharge, rootColourOffRows_single_shared h hn hv,
    Finset.sum_empty, rootColourPartner_single_shared h hn hv, h.X_root, ham_self,
    sub_zero, zero_add] using root_colour_holding_charge_le h

lemma rootColourCharge_zero_neighbours
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b)
    (hn : rootNeighbours FY Y v a = ∅) (hl : a ∈ FY.list v) :
    rootColourCharge FX FY X Y v = -1 := by
  have hset : flipSet FY.graph Y v a = {v} := by
    rw [root_flipSet_eq FY Y v a (by simpa only [h.Y_root] using h.colours_ne)]
    simp only [rootFamily, hn, Finset.image_empty, Finset.biUnion_empty, Finset.insert_empty]
  have hout : flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a = X := by
    funext w
    by_cases hw : w = v
    · subst w
      rw [flipConfiguration_at_start, h.X_root]
    · have hnw : w ∉ flipSet FY.graph Y v a := by simpa only [hset, Finset.mem_singleton] using hw
      rw [flipConfiguration_of_not_mem hnw]
      exact (h.agree_off_root w hw).symm
  have ha : flipAllowed FY (flipSet FY.graph Y v a)
      (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) := by
    intro w hw
    have hwv : w = v := by simpa only [hset, Finset.mem_singleton] using hw
    subst w
    rwa [flipConfiguration_at_start]
  have hrate : scaledMoveMass FY Y v a = 1 := by
    rw [scaledMoveMass_of_allowed FY Y v a
      (by simpa only [h.Y_root] using h.colours_ne) ha, hset, Finset.card_singleton]
    rfl
  have hpart : rootColourPartner FX FY X Y v = X :=
    rootColourPartner_of_card_ne_one FX FY X Y v (by simp only [h.X_root, hn, Finset.card_empty]; omega)
  simp only [rootColourCharge, rootColourOffCharge, rootColourOffRows, h.X_root, hn,
    Finset.image_empty, Finset.filter_empty, Finset.sum_empty, hpart, hout, hrate, ham_self]
  norm_num

theorem rootColourCharge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    rootColourCharge FX FY X Y v ≤
      (11 / 6 : ℝ) * (rootNeighbours FY Y v a).card - (if a ∈ FY.list v then 1 else 0) := by
  by_cases hl : a ∈ FY.list v
  · rw [if_pos hl]
    by_cases hzero : (rootNeighbours FY Y v a).card = 0
    · have hn := Finset.card_eq_zero.mp hzero
      rw [rootColourCharge_zero_neighbours h hn hl, hzero]
      norm_num
    · by_cases hone : (rootNeighbours FY Y v a).card = 1
      · obtain ⟨u, hn⟩ := Finset.card_eq_one.mp hone
        rw [hone]
        by_cases hv : v ∈ flipSet FX.graph X u b
        · have hb := rootColourCharge_single_shared_le h hn hv
          norm_num
          linarith
        · have hb := rootColourCharge_single_le h hn hv hl
          norm_num
          linarith
      · have hpart : rootColourPartner FX FY X Y v = X :=
          rootColourPartner_of_card_ne_one FX FY X Y v (by simpa only [h.X_root] using hone)
        have hb := root_colour_holding_charge_le h
        have hoff := rootColourOffCharge_le_degree h
        have hn : (2 : ℝ) ≤ (rootNeighbours FY Y v a).card := by exact_mod_cast (show 2 ≤ (rootNeighbours FY Y v a).card by omega)
        simp only [rootColourCharge, hpart, ham_self, sub_zero, h.X_root]
        linarith
  · rw [if_neg hl, sub_zero]
    have ha : ¬ flipAllowed FY (flipSet FY.graph Y v a)
        (flipConfiguration Y (flipSet FY.graph Y v a) (Y v) a) := by
      intro ha
      have hv := ha v self_mem_flipSet
      rw [flipConfiguration_at_start] at hv
      exact hl hv
    simp only [rootColourCharge, h.X_root,
      scaledMoveMass_of_blocked FY Y h.properY v a ha, mul_zero, add_zero]
    have hoff := rootColourOffCharge_le_degree h
    have hn : 0 ≤ ((rootNeighbours FY Y v a).card : ℝ) := by positivity
    linarith

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.RootColourCharge

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardRootCost =====
section

/-! Exact signed cost accounting for the two actual root-colour matches. -/
namespace ZeroFreeness
open PottsCI PottsCI.FinDist PottsCI.Vigoda
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance hardRootCostConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def rootBaseline (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
    ham Y SY * (hardStep FY Y).w SY

def rootPointCorrection (FX FY : HardListInstance V C) (X Y : V → C) (v : V) : ℝ :=
  let SY := flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)
  (hardStep FY Y).w SY * hamDefect X Y (rootColourPartner FX FY X Y v) SY

/-- Baseline size charges plus the exact prescribed match correction
are precisely the root-colour charge in probability units. -/
theorem rootBaseline_add_correction (FX FY : HardListInstance V C)
    (X Y : V → C) (v : V) :
    rootBaseline FX FY X Y v + rootPointCorrection FX FY X Y v =
      rootColourCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hN : ((Fintype.card V : ℝ) * Fintype.card C) ≠ 0 := by positivity
  unfold rootBaseline rootPointCorrection rootColourCharge scaledMoveMass hamDefect
  field_simp
  ring

/-- The full constructed matrix adds exactly two root-colour corrections
to the already assembled regular-colour completion charge. -/
theorem fullHard_charge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (fullHardPartial h) X Y =
      hamCompletionCharge (globalRegularPartial h) X Y +
        rootPointCorrection FX FY X Y v + rootPointCorrection FY FX Y X v := by
  have hc : (fullHardPartial h).cost (hamDefect X Y) =
      (globalRegularPartial h).cost (hamDefect X Y) +
        rootPointCorrection FX FY X Y v + rootPointCorrection FY FX Y X v := by
    simp only [PartialCoupling.cost, fullHardPartial_w h, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp only [rootPointCorrection]
    congr 1
    unfold hamDefect
    rw [ham_comm
      (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v))]
    ring
  change _ + _ + (fullHardPartial h).cost (hamDefect X Y) = _
  rw [hc]
  unfold hamCompletionCharge PartialCoupling.completionCharge
  change _ + _ + ((globalRegularPartial h).cost (hamDefect X Y) + _ + _) =
    _ + _ + (globalRegularPartial h).cost (hamDefect X Y) + _ + _
  ring

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardRootCost

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardBaselinePartition =====
section

/-! The true residual support is partitioned by colour. Consequently
the common matching's entire completion charge is the sum of the local
baseline charges, with zero holding contribution. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda PottsCI.FinDist RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
set_option linter.unusedSectionVars false
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
local instance baselinePartitionConfigDecEq : DecidableEq (V → C) := Classical.decEq _

def baselineRootRows (FX FY : HardListInstance V C) (X Y : V → C) (v : V) :
    Finset (V → C) :=
  insert (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v))
    (rootColourOffRows FX FY X Y v)

lemma rootColourOffRows_not_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (_hcb : c ≠ b)
    {U : V → C} (hU : U ∈ rootColourOffRows FX FY X Y v) :
    U ∉ regularMoveRows FX X v b c := by
  have hr := (Finset.mem_filter.mp hU).2
  obtain ⟨u, hu, hmove⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
  have hXu : X u = a := (h.agree_off_root u (rootNeighbour_ne_root hu)).trans
    ((mem_rootNeighbours.mp hu).2.trans h.X_root)
  intro hm
  rcases (mem_regularMoveRows FX X v b c U).mp hm with heq | ⟨w, hw, heq⟩
  · have he := congrFun heq v
    rw [flipConfiguration_at_start, hr, h.X_root] at he
    exact hca he.symm
  · have heq' : flipConfiguration X (flipSet FX.graph X u b) (X u) b =
        flipConfiguration X (flipSet FX.graph X w b) (X w) b := by
      simpa only [h.Y_root] using hmove.trans heq
    exact hca (component_move_colour_unique FX.graph X u w b a c hXu
      (mem_rootNeighbours.mp hw).2 h.colours_ne heq').symm

lemma baselineRootRows_disjoint_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    Disjoint (baselineRootRows FX FY X Y v) (regularMoveRows FX X v b c) := by
  apply Finset.disjoint_left.mpr
  intro U hU hreg
  rcases Finset.mem_insert.mp hU with rfl | hoff
  · exact oppositeRootMove_not_regular h hca hcb (by simpa only [h.Y_root] using hreg)
  · exact rootColourOffRows_not_regular h hca hcb hoff hreg

lemma baselineRootRows_disjoint_allRegular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    Disjoint (baselineRootRows FX FY X Y v) (allRegularRows FX X v a b) := by
  apply Finset.disjoint_left.mpr
  intro U hU hreg
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hreg
  exact Finset.disjoint_left.mp
    (baselineRootRows_disjoint_regular h c.property.1 c.property.2) hU hc

/-- Every nonzero residual move-size term belongs to exactly one colour
block. This is derived from the concrete transition support. -/
theorem common_left_baseline_support
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (U : V → C)
    (hU : U ∉ baselineRootRows FX FY X Y v ∪ allRegularRows FX X v a b) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U = 0 := by
  by_cases heq : U = X
  · simp only [heq, ham_self, mul_zero]
  by_cases hz : (hardCommonOffRootPartial FX FY X Y v).leftResidual U = 0
  · rw [hz, zero_mul]
  have hp := lt_of_le_of_ne
    ((hardCommonOffRootPartial FX FY X Y v).leftResidual_nonneg U) (Ne.symm hz)
  exfalso
  apply hU
  rcases hardCommon_residual_exhaustion h U heq hp with
    ⟨c, hca, hout⟩ | ⟨c, u, hcb, hu, hout, hv⟩
  · by_cases hcb : c = b
    · apply Finset.mem_union_left
      apply Finset.mem_insert.mpr
      left
      simpa only [h.Y_root, hcb] using hout
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨⟨c, hca, hcb⟩, Finset.mem_univ _,
        (mem_regularMoveRows FX X v b c U).mpr (Or.inl hout)⟩
  · by_cases hca : c = a
    · apply Finset.mem_union_left
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨u, ?_, ?_⟩
        · simpa only [h.X_root, hca] using hu
        · simpa only [h.Y_root] using hout.symm
      · rw [hout, flipConfiguration_of_not_mem hv]
    · apply Finset.mem_union_right
      have huX : u ∈ rootNeighbours FX X v c := (h.rootNeighbours_eq hca hcb).symm ▸ hu
      exact Finset.mem_biUnion.mpr ⟨⟨c, hca, hcb⟩, Finset.mem_univ _,
        (mem_regularMoveRows FX X v b c U).mpr (Or.inr ⟨u, huX, hout⟩)⟩

lemma rootColourOffRows_common_leftResidual
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) {U : V → C}
    (hU : U ∈ rootColourOffRows FX FY X Y v) :
    (hardCommonOffRootPartial FX FY X Y v).leftResidual U = (hardStep FX X).w U := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
  have hbad := regular_piece_inverse_improper h.symm u hu
  rw [h.Y_root]
  unfold PartialCoupling.leftResidual
  simp only [hardCommonOffRoot_row_zero_of_improper FX FY X Y v h.properY _ hbad,
    Finset.sum_const_zero, sub_zero]

lemma rootMove_not_rootColourOffRows
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v) ∉
      rootColourOffRows FX FY X Y v := by
  intro hm
  have he := (Finset.mem_filter.mp hm).2
  rw [flipConfiguration_at_start, h.X_root, h.Y_root] at he
  exact h.colours_ne he.symm

lemma baselineRootRows_sum
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (∑ U ∈ baselineRootRows FX FY X Y v,
      (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
        ham X (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) *
          (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) := by
  rw [baselineRootRows, Finset.sum_insert (rootMove_not_rootColourOffRows h)]
  have hr := regular_root_common_leftResidual h (c := Y v)
    (by rw [h.Y_root]; exact h.colours_ne.symm)
  rw [hr]
  have hs : (∑ U ∈ rootColourOffRows FX FY X Y v,
      (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) := by
    rw [rootColourOffCharge, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro U hU
    rw [rootColourOffRows_common_leftResidual h hU]
    have hN : ((Fintype.card V : ℝ) * Fintype.card C) ≠ 0 := by positivity
    field_simp
  rw [hs]
  ring

theorem common_left_baseline_partition
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (∑ U, (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      (∑ c : RegularColour a b, ∑ U ∈ regularMoveRows FX X v b c.val,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) +
      rootColourOffCharge FX FY X Y v / ((Fintype.card V : ℝ) * Fintype.card C) +
        ham X (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) *
          (hardStep FX X).w (flipConfiguration X (flipSet FX.graph X v (Y v)) (X v) (Y v)) := by
  have hs : (∑ U, (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U) =
      ∑ U ∈ baselineRootRows FX FY X Y v ∪ allRegularRows FX X v a b,
        (hardCommonOffRootPartial FX FY X Y v).leftResidual U * ham X U := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U _ hU
    exact common_left_baseline_support h U hU
  rw [hs, Finset.sum_union (baselineRootRows_disjoint_allRegular h), baselineRootRows_sum h]
  have hdis : (↑(Finset.univ : Finset (RegularColour a b)) : Set (RegularColour a b)).PairwiseDisjoint
      (fun c => regularMoveRows FX X v b c.val) := by
    intro c _ d _ hcd
    exact regularMoveRows_disjoint h c.property.1 c.property.2 d.property.1 d.property.2
      (fun he => hcd (Subtype.ext he))
  rw [allRegularRows, Finset.sum_biUnion hdis]
  ring

lemma common_rightResidual_eq_swapped_left
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (Z : V → C) :
    (hardCommonOffRootPartial FX FY X Y v).rightResidual Z =
      (hardCommonOffRootPartial FY FX Y X v).leftResidual Z := by
  unfold PartialCoupling.rightResidual PartialCoupling.leftResidual
  simp only [hardCommonOffRoot_transpose_w h]

lemma sum_regularColour_swap (a b : C) (f : C → ℝ) :
    (∑ c : RegularColour b a, f c.val) = ∑ c : RegularColour a b, f c.val := by
  let e : RegularColour b a ≃ RegularColour a b :=
    { toFun := fun c => ⟨c.val, c.property.2, c.property.1⟩
      invFun := fun c => ⟨c.val, c.property.2, c.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem common_right_baseline_partition
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (∑ Z, (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) =
      (∑ c : RegularColour a b, ∑ Z ∈ regularMoveRows FY Y v a c.val,
        (hardCommonOffRootPartial FX FY X Y v).rightResidual Z * ham Y Z) +
      rootColourOffCharge FY FX Y X v / ((Fintype.card V : ℝ) * Fintype.card C) +
        ham Y (flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)) *
          (hardStep FY Y).w (flipConfiguration Y (flipSet FY.graph Y v (X v)) (Y v) (X v)) := by
  simp only [common_rightResidual_eq_swapped_left h]
  rw [common_left_baseline_partition h.symm]
  congr 2
  exact sum_regularColour_swap a b (fun c => ∑ Z ∈ regularMoveRows FY Y v a c,
    (hardCommonOffRootPartial FY FX Y X v).leftResidual Z * ham Y Z)

/-- Every pair in the common matching still differs at exactly the root,
so this part of the actual coupling has zero signed drift cost. -/
theorem hardCommonOffRoot_cost_hamDrift
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (hardCommonOffRootPartial FX FY X Y v).cost hamDrift = 0 := by
  have hz (U Z : V → C) :
      (hardCommonOffRootPartial FX FY X Y v).w U Z * hamDrift U Z = 0 := by
    by_cases hm : U v = X v ∧ U ≠ X ∧ Z = replaceRoot U v (Y v)
    · have heq : (Finset.univ.filter fun w => U w ≠ replaceRoot U v (Y v) w) = {v} := by
        ext w
        by_cases hw : w = v
        · subst w
          simp only [h.Y_root, ne_eq, Finset.mem_filter, Finset.mem_univ, hm.1, h.X_root,
              replaceRoot_at_root, h.colours_ne, not_false_eq_true, and_self, Finset.mem_singleton]
        · simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, replaceRoot_off_root _ _ _ _ hw,
            not_true_eq_false, and_false, Finset.mem_singleton, hw]
      have hd : ham U Z = 1 := by
        rw [hm.2.2]
        simp only [ham, hamCard, ne_eq, heq, Finset.card_singleton, Nat.cast_one]
      simp only [hamDrift, hd, sub_self, mul_zero]
    · have hw : (hardCommonOffRootPartial FX FY X Y v).w U Z = 0 := if_neg hm
      rw [hw, zero_mul]
  simp only [PartialCoupling.cost, hz, Finset.sum_const_zero]

/-- Complete baseline accounting for the concrete hard transition rows.
The common component matches have zero drift; all remaining move-size
charges are exactly the regular blocks and the two root-colour baselines. -/
theorem common_hamCompletionCharge_partition
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (hardCommonOffRootPartial FX FY X Y v) X Y =
      (∑ c : RegularColour a b, regularBaseline FX FY X Y v c.val) +
        rootBaseline FX FY X Y v + rootBaseline FY FX Y X v := by
  rw [hamCompletionCharge, PartialCoupling.completionCharge_eq,
    hardCommonOffRoot_cost_hamDrift h, zero_add,
    common_left_baseline_partition h, common_right_baseline_partition h]
  simp only [regularBaseline, rootBaseline, h.X_root, h.Y_root, Finset.sum_add_distrib]
  ring

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardBaselinePartition

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.VigodaFlexibleCharge =====
section

/-! The exceptional two-neighbour certificate permits either maximizing
component when component sizes tie. -/
namespace ZeroFreeness.VigodaArithmetic
noncomputable section

def flexibleFamily (r s : ℕ) (f g pick : Bool) : FamilyCharge :=
  let P := if f && g then scaledP (1 + r + s) else 0
  let u := (if f then scaledP r else 0) - if pick then P else 0
  let w := (if g then scaledP s else 0) - if pick then 0 else P
  { rootCost := (if pick then (s : ℤ) else r) * P
    firstResidual := u
    secondResidual := w
    firstCost := (r : ℤ) * u
    secondCost := (s : ℤ) * w }

def flexibleCharge (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) : ℤ :=
  let a := flexibleFamily r₁ r₂ f₁ f₂ pickA
  let b := flexibleFamily s₁ s₂ g₁ g₂ pickB
  a.rootCost + b.rootCost + a.firstCost + a.secondCost + b.firstCost + b.secondCost -
    min a.firstResidual b.firstResidual - min a.secondResidual b.secondResidual

lemma flexibleFamily_cap (r s : ℕ) (f g pick : Bool) :
    flexibleFamily (min r 7) (min s 7) f g pick = flexibleFamily r s f g pick := by
  by_cases hr : r ≤ 7 <;> by_cases hs : s ≤ 7
  · rw [Nat.min_eq_left hr, Nat.min_eq_left hs]
  · have hs7 : 7 ≤ s := by omega
    have hroot : scaledP (1 + r + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    have hroot' : scaledP (1 + r + 7) = 0 := scaledP_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_left hr, Nat.min_eq_right hs7, flexibleFamily,
      hroot, hroot', scaledP_zero_of_seven_le s hs7, show scaledP 7 = 0 from rfl]
    cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ite_self, mul_zero,
        sub_zero, sub_self, mul_ite, Nat.cast_ofNat]
  · have hr7 : 7 ≤ r := by omega
    have hroot : scaledP (1 + r + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    have hroot' : scaledP (1 + 7 + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_left hs, Nat.min_eq_right hr7, flexibleFamily,
      hroot, hroot', scaledP_zero_of_seven_le r hr7, show scaledP 7 = 0 from rfl]
    cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Bool.and_eq_true,
        ite_self, mul_zero, sub_self, sub_zero, mul_ite]
  · have hr7 : 7 ≤ r := by omega
    have hs7 : 7 ≤ s := by omega
    have hroot : scaledP (1 + r + s) = 0 := scaledP_zero_of_seven_le _ (by omega)
    simp only [Nat.min_eq_right hr7, Nat.min_eq_right hs7, flexibleFamily, hroot,
      scaledP_zero_of_seven_le r hr7, scaledP_zero_of_seven_le s hs7,
      show scaledP 7 = 0 from rfl, show scaledP (1 + 7 + 7) = 0 from rfl]
    cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Bool.and_eq_true,
        ite_self, mul_zero, sub_self]

lemma flexibleCharge_cap (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) :
    flexibleCharge (min r₁ 7) (min r₂ 7) (min s₁ 7) (min s₂ 7) f₁ f₂ g₁ g₂ pickA pickB =
      flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB := by
  simp only [flexibleCharge, flexibleFamily_cap]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Under its pick-side condition, every flexible family record with sizes in `[1, 7]`
is bounded (7^2 * 2^3 cases, checked by Lean's kernel). -/
theorem flexibleFamily_bounded (r s : Fin 7) (f g pick : Bool)
    (h : if pick then s.val ≤ r.val else r.val ≤ s.val) :
    (flexibleFamily (r.val + 1) (s.val + 1) f g pick).bounded = true := by
  revert r s f g pick
  decide +kernel

theorem flexibleCharge_small (r₁ r₂ s₁ s₂ : Fin 7) (f₁ f₂ g₁ g₂ pickA pickB : Bool) :
    (if pickA then r₂.val ≤ r₁.val else r₁.val ≤ r₂.val) →
    (if pickB then s₂.val ≤ s₁.val else s₁.val ≤ s₂.val) →
    flexibleCharge (r₁.val + 1) (r₂.val + 1) (s₁.val + 1) (s₂.val + 1)
      f₁ f₂ g₁ g₂ pickA pickB ≤ 224 := by
  intro hA hB
  exact FamilyCharge.pair_charge_le _ _ (flexibleFamily_bounded r₁ r₂ f₁ f₂ pickA hA)
    (flexibleFamily_bounded s₁ s₂ g₁ g₂ pickB hB)

theorem flexibleCharge_le (r₁ r₂ s₁ s₂ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (f₁ f₂ g₁ g₂ pickA pickB : Bool)
    (hA : if pickA then r₂ ≤ r₁ else r₁ ≤ r₂)
    (hB : if pickB then s₂ ≤ s₁ else s₁ ≤ s₂) :
    flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB ≤ 224 := by
  have h (r : ℕ) (hr : 1 ≤ r) : min r 7 - 1 + 1 = min r 7 := by omega
  let R₁ : Fin 7 := ⟨min r₁ 7 - 1, by omega⟩
  let R₂ : Fin 7 := ⟨min r₂ 7 - 1, by omega⟩
  let S₁ : Fin 7 := ⟨min s₁ 7 - 1, by omega⟩
  let S₂ : Fin 7 := ⟨min s₂ 7 - 1, by omega⟩
  have hA' : if pickA then R₂.val ≤ R₁.val else R₁.val ≤ R₂.val := by
    dsimp [R₁, R₂]
    cases pickA <;> simp only [Bool.false_eq_true, ↓reduceIte, tsub_le_iff_right, inf_le_iff, Nat.reduceLeDiff] at hA ⊢ <;> omega
  have hB' : if pickB then S₂.val ≤ S₁.val else S₁.val ≤ S₂.val := by
    dsimp [S₁, S₂]
    cases pickB <;> simp only [Bool.false_eq_true, ↓reduceIte, tsub_le_iff_right, inf_le_iff, Nat.reduceLeDiff] at hB ⊢ <;> omega
  have hc := flexibleCharge_small R₁ R₂ S₁ S₂ f₁ f₂ g₁ g₂ pickA pickB hA' hB'
  dsimp [R₁, R₂, S₁, S₂] at hc
  rw [h r₁ hr₁, h r₂ hr₂, h s₁ hs₁, h s₂ hs₂, flexibleCharge_cap] at hc
  exact hc

end
end ZeroFreeness.VigodaArithmetic

end -- module ZeroFreeness.Coupling.Vigoda.VigodaFlexibleCharge

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.VigodaFlexibleFormula =====
section

namespace ZeroFreeness.VigodaArithmetic
noncomputable section

def flexibleFirstResidual (r s : ℕ) (f g pick : Bool) : ℝ :=
  (if f then PottsCI.Vigoda.vigodaMass r else 0) - if pick then familyRootRate r s f g else 0

def flexibleSecondResidual (r s : ℕ) (f g pick : Bool) : ℝ :=
  (if g then PottsCI.Vigoda.vigodaMass s else 0) - if pick then 0 else familyRootRate r s f g

def flexibleRootCost (r s : ℕ) (f g pick : Bool) : ℝ :=
  (if pick then (s : ℝ) else r) * familyRootRate r s f g

def flexibleFormula (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) : ℝ :=
  flexibleRootCost r₁ r₂ f₁ f₂ pickA + flexibleRootCost s₁ s₂ g₁ g₂ pickB +
  pairCharge r₁ s₁ (flexibleFirstResidual r₁ r₂ f₁ f₂ pickA)
    (flexibleFirstResidual s₁ s₂ g₁ g₂ pickB) +
  pairCharge r₂ s₂ (flexibleSecondResidual r₁ r₂ f₁ f₂ pickA)
    (flexibleSecondResidual s₁ s₂ g₁ g₂ pickB)

lemma flexibleFamily_root_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).rootCost : ℝ) = 84 * flexibleRootCost r s f g pick := by
  simp only [flexibleFamily, flexibleRootCost, familyRootRate]
  push_cast
  simp only [scaledP_eq_profile]
  split_ifs <;> ring

lemma flexibleFamily_first_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).firstResidual : ℝ) =
      84 * flexibleFirstResidual r s f g pick := by
  simp only [flexibleFamily, flexibleFirstResidual, familyRootRate]
  push_cast
  simp only [scaledP_eq_profile]
  split_ifs <;> ring

lemma flexibleFamily_second_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).secondResidual : ℝ) =
      84 * flexibleSecondResidual r s f g pick := by
  simp only [flexibleFamily, flexibleSecondResidual, familyRootRate]
  push_cast
  simp only [scaledP_eq_profile]
  split_ifs <;> ring

lemma flexibleFamily_firstCost_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).firstCost : ℝ) =
      84 * (r : ℝ) * flexibleFirstResidual r s f g pick := by
  change (((r : ℤ) * (flexibleFamily r s f g pick).firstResidual : ℤ) : ℝ) = _
  rw [Int.cast_mul, Int.cast_natCast, flexibleFamily_first_cast]
  ring

lemma flexibleFamily_secondCost_cast (r s : ℕ) (f g pick : Bool) :
    ((flexibleFamily r s f g pick).secondCost : ℝ) =
      84 * (s : ℝ) * flexibleSecondResidual r s f g pick := by
  change (((s : ℤ) * (flexibleFamily r s f g pick).secondResidual : ℤ) : ℝ) = _
  rw [Int.cast_mul, Int.cast_natCast, flexibleFamily_second_cast]
  ring

lemma flexibleCharge_eq_formula (r₁ r₂ s₁ s₂ : ℕ) (f₁ f₂ g₁ g₂ pickA pickB : Bool) :
    (flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB : ℝ) =
      84 * flexibleFormula r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB := by
  simp only [flexibleCharge, Int.cast_add, Int.cast_sub, Int.cast_min]
  rw [flexibleFamily_root_cast, flexibleFamily_root_cast,
    flexibleFamily_firstCost_cast, flexibleFamily_secondCost_cast,
    flexibleFamily_firstCost_cast, flexibleFamily_secondCost_cast,
    flexibleFamily_first_cast, flexibleFamily_first_cast,
    flexibleFamily_second_cast, flexibleFamily_second_cast]
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 84),
    ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 84)]
  unfold flexibleFormula pairCharge
  ring

theorem flexibleFormula_le (r₁ r₂ s₁ s₂ : ℕ)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (f₁ f₂ g₁ g₂ pickA pickB : Bool)
    (hA : if pickA then r₂ ≤ r₁ else r₁ ≤ r₂)
    (hB : if pickB then s₂ ≤ s₁ else s₁ ≤ s₂) :
    flexibleFormula r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB ≤ 8 / 3 := by
  have hb : (flexibleCharge r₁ r₂ s₁ s₂ f₁ f₂ g₁ g₂ pickA pickB : ℝ) ≤ 224 := by
    exact_mod_cast flexibleCharge_le r₁ r₂ s₁ s₂ hr₁ hr₂ hs₁ hs₂
      f₁ f₂ g₁ g₂ pickA pickB hA hB
  rw [flexibleCharge_eq_formula] at hb
  linarith

end
end ZeroFreeness.VigodaArithmetic

end -- module ZeroFreeness.Coupling.Vigoda.VigodaFlexibleFormula

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.RegularColourTwo =====
section

/-! The actual two-neighbour regular-colour case and the complete regular
colour charge bound. -/
namespace ZeroFreeness.RegularColourCharge
open Finset PottsCI PottsCI.Vigoda RootComponentGeometry VigodaArithmetic
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [Fintype C]

lemma perColourCharge_le_familyCosts {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hN : (rootNeighbours FX X v c).Nonempty) :
    perColourCharge h hca hcb ≤ rootCharge FX X v c + rootCharge FY Y v c +
      familyResidualCost FX X v c + familyResidualCost FY Y v c := by
  have hsaving : 0 ≤ ∑ i, IncidenceMatching.atIncidence (componentOf FX X v c)
      (oppositeComponentOf h hca hcb) (fun S => residual FX X v c S)
      (fun S => residual FY Y v c S) i := by
    exact sum_nonneg fun i _ => IncidenceMatching.atIncidence_nonneg _ _ _ _
      (residual_nonneg FX X v c (by rwa [h.X_root]))
      (residual_nonneg FY Y v c (by rwa [h.Y_root])) i
  simp only [perColourCharge, if_pos hN, offRootCharge, familyResidualCost]
  linarith

lemma perColourCharge_le_two_shared_left {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hST : offRootComponent FX X v (X v) c u = offRootComponent FX X v (X v) c w) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hleft := familyResidualCost_le_half_of_shared FX X v u w c
    (by rwa [h.X_root]) huw hN hST
  have hroot := rootCharge_le_sixth_two_neighbours FY Y v u w c (by rwa [h.Y_root]) hNY
  have hright := familyResidualCost_le_two FY Y v u w c hNY
  have htotal := perColourCharge_le_familyCosts h hca hcb (by rw [hN]; exact insert_nonempty _ _)
  linarith

lemma perColourCharge_le_two_shared_right {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hST : offRootComponent FY Y v (Y v) c u = offRootComponent FY Y v (Y v) c w) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hright := familyResidualCost_le_half_of_shared FY Y v u w c
    (by rwa [h.Y_root]) huw hNY hST
  have hroot := rootCharge_le_sixth_two_neighbours FX X v u w c (by rwa [h.X_root]) hN
  have hleft := familyResidualCost_le_two FX X v u w c hN
  have htotal := perColourCharge_le_familyCosts h hca hcb (by rw [hN]; exact insert_nonempty _ _)
  linarith

def feasibleBool (F : HardListInstance V C) (X : V → C) (v : V) (c : C) (S : Finset V) : Bool :=
  decide (flipAllowed F S (flipConfiguration X S (X v) c))

def picksFirst (F : HardListInstance V C) (X : V → C) (v u : V) (c : C) : Bool :=
  decide (largestPiece F X v c = offRootComponent F X v (X v) c u)

theorem two_piece_formulas (F : HardListInstance V C) (X : V → C) (v u w : V) (c : C)
    (hc : c ≠ X v) (hav : c ∈ F.list v) (hN : rootNeighbours F X v c = {u, w})
    (hST : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    let S := offRootComponent F X v (X v) c u
    let T := offRootComponent F X v (X v) c w
    let f := feasibleBool F X v c S
    let g := feasibleBool F X v c T
    let p := picksFirst F X v u c
    (if p then T.card ≤ S.card else S.card ≤ T.card) ∧
    rootCharge F X v c = flexibleRootCost S.card T.card f g p ∧
    residual F X v c S = flexibleFirstResidual S.card T.card f g p ∧
    residual F X v c T = flexibleSecondResidual S.card T.card f g p := by
  dsimp only
  let S := offRootComponent F X v (X v) c u
  let T := offRootComponent F X v (X v) c w
  have hF : rootFamily F X v c = {S, T} := by simp [rootFamily, hN, S, T]
  have hn : (rootNeighbours F X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  have hS : S ∈ rootFamily F X v c := by rw [hF]; simp
  have hT : T ∈ rootFamily F X v c := by rw [hF]; simp
  have hsize : (flipSet F.graph X v c).card = 1 + S.card + T.card :=
    root_flipSet_card_two_neighbours F X v u w c hc hN hST
  have hrate : rootRate F X v c = familyRootRate S.card T.card
      (feasibleBool F X v c S) (feasibleBool F X v c T) := by
    unfold rootRate familyRootRate feasibleBool
    rw [root_flipAllowed_iff F X v c hc, hF]
    simp [hav, hsize, Bool.and_eq_true]
  have hmax := largestPiece_mem F X v c hn
  rw [hF, mem_insert, mem_singleton] at hmax
  by_cases hp : largestPiece F X v c = S
  · have hge := largestPiece_max F X v c hn T hT
    rw [hp] at hge
    have hTne : T ≠ largestPiece F X v c := by rw [hp]; exact hST.symm
    have hpB : picksFirst F X v u c = true := by simp [picksFirst, hp, S]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [picksFirst, S, hp] using hge
    · unfold rootCharge flexibleRootCost
      rw [hsize, hp, hrate]
      simp only [picksFirst, show largestPiece F X v c = offRootComponent F X v (X v) c u from hp,
        decide_true, ↓reduceIte]
      push_cast
      ring
    · change residual F X v c S = flexibleFirstResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleFirstResidual
      rw [if_pos hp.symm, hpB, hrate]
      simp [pieceRate, feasibleBool]
    · change residual F X v c T = flexibleSecondResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleSecondResidual
      rw [if_neg hTne, hpB]
      simp [pieceRate, feasibleBool]
  · have hpT : largestPiece F X v c = T := hmax.resolve_left hp
    have hge := largestPiece_max F X v c hn S hS
    rw [hpT] at hge
    have hSne : S ≠ largestPiece F X v c := by rw [hpT]; exact hST
    have hpB : picksFirst F X v u c = false := by
      change decide (largestPiece F X v c = S) = false
      simp [hp]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [picksFirst, S, hp] using hge
    · unfold rootCharge flexibleRootCost
      rw [hsize, hpT, hrate]
      simp only [picksFirst, show ¬largestPiece F X v c = offRootComponent F X v (X v) c u from hp,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    · change residual F X v c S = flexibleFirstResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleFirstResidual
      rw [if_neg hSne, hpB]
      simp [pieceRate, feasibleBool]
    · change residual F X v c T = flexibleSecondResidual S.card T.card
        (feasibleBool F X v c S) (feasibleBool F X v c T) (picksFirst F X v u c)
      unfold residual flexibleSecondResidual
      rw [if_pos hpT.symm, hpB, hrate]
      simp [pieceRate, feasibleBool]

omit [Fintype C] in
lemma componentOf_injective_two (F : HardListInstance V C) (X : V → C)
    (v u w : V) (c : C) (hN : rootNeighbours F X v c = {u, w})
    (hST : offRootComponent F X v (X v) c u ≠ offRootComponent F X v (X v) c w) :
    Function.Injective (componentOf F X v c) := by
  intro i j hij
  apply Subtype.ext
  have hi : i.val = u ∨ i.val = w := by simpa only [hN, mem_insert, mem_singleton] using i.property
  have hj : j.val = u ∨ j.val = w := by simpa only [hN, mem_insert, mem_singleton] using j.property
  have hc := congrArg Subtype.val hij
  change offRootComponent F X v (X v) c i.val = offRootComponent F X v (X v) c j.val at hc
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact hi.trans hj.symm
  · exact (hST (by simpa only [hi, hj] using hc)).elim
  · exact (hST (by simpa only [hj, hi] using hc.symm)).elim
  · exact hi.trans hj.symm

omit [Fintype V] [Fintype C] in
lemma incidence_count_eq_one_of_injective {I A : Type*} [Fintype I] [DecidableEq A]
    (f : I → A) (hf : Function.Injective f) (i : I) :
    IncidenceMatching.count f (f i) = 1 := by
  simp only [IncidenceMatching.count, hf.eq_iff]
  apply card_eq_one.mpr
  refine ⟨i, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]

theorem offRootCharge_two_distinct {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hAX : offRootComponent FX X v (X v) c u ≠ offRootComponent FX X v (X v) c w)
    (hBY : offRootComponent FY Y v (Y v) c u ≠ offRootComponent FY Y v (Y v) c w) :
    let A₁ := offRootComponent FX X v (X v) c u
    let A₂ := offRootComponent FX X v (X v) c w
    let B₁ := offRootComponent FY Y v (Y v) c u
    let B₂ := offRootComponent FY Y v (Y v) c w
    offRootCharge h hca hcb =
      pairCharge A₁.card B₁.card (residual FX X v c A₁) (residual FY Y v c B₁) +
      pairCharge A₂.card B₂.card (residual FX X v c A₂) (residual FY Y v c B₂) := by
  dsimp only
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hcountA := incidence_count_eq_one_of_injective (componentOf FX X v c)
    (componentOf_injective_two FX X v u w c hN hAX)
  have hcountB := incidence_count_eq_one_of_injective (oppositeComponentOf h hca hcb)
    ((componentOf_injective_two FY Y v u w c hNY hBY).comp
      (rootIncidenceEquiv h hca hcb).injective)
  unfold offRootCharge
  rw [IncidenceMatching.charge_as_incidence_sum _ _
    (componentOf_surjective FX X v c) (oppositeComponentOf_surjective h hca hcb)]
  simp only [IncidenceMatching.atIncidence, IncidenceMatching.share,
    hcountA, hcountB, Nat.cast_one, div_one]
  let H (z : V) := pairCharge
    (offRootComponent FX X v (X v) c z).card (offRootComponent FY Y v (Y v) c z).card
    (residual FX X v c (offRootComponent FX X v (X v) c z))
    (residual FY Y v c (offRootComponent FY Y v (Y v) c z))
  change (∑ i : RootIncidence FX X v c, H i.val) = H u + H w
  rw [← Finset.sum_subtype (F := inferInstance) (rootNeighbours FX X v c)
    (fun _ => Iff.rfl) H, hN, sum_pair huw]

theorem perColourCharge_le_two_distinct {FX FY : HardListInstance V C} {X Y : V → C}
    {v u w : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b)
    (hca : c ≠ a) (hcb : c ≠ b) (hav : c ∈ FX.list v) (huw : u ≠ w)
    (hN : rootNeighbours FX X v c = {u, w})
    (hAX : offRootComponent FX X v (X v) c u ≠ offRootComponent FX X v (X v) c w)
    (hBY : offRootComponent FY Y v (Y v) c u ≠ offRootComponent FY Y v (Y v) c w) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  have hNY : rootNeighbours FY Y v c = {u, w} := by rwa [← h.rootNeighbours_eq hca hcb]
  have hX := two_piece_formulas FX X v u w c (by rwa [h.X_root]) hav hN hAX
  have hY := two_piece_formulas FY Y v u w c (by rwa [h.Y_root])
    ((h.root_list_regular_iff c hca hcb).mp hav) hNY hBY
  dsimp only at hX hY
  have hpos (F : HardListInstance V C) (Z : V → C) (z : V) :
      1 ≤ (offRootComponent F Z v (Z v) c z).card :=
    card_pos.mpr ⟨z, self_mem_offRootComponent F Z v z (Z v) c⟩
  have hbound := flexibleFormula_le
    (offRootComponent FX X v (X v) c u).card (offRootComponent FX X v (X v) c w).card
    (offRootComponent FY Y v (Y v) c u).card (offRootComponent FY Y v (Y v) c w).card
    (hpos FX X u) (hpos FX X w) (hpos FY Y u) (hpos FY Y w)
    (feasibleBool FX X v c (offRootComponent FX X v (X v) c u))
    (feasibleBool FX X v c (offRootComponent FX X v (X v) c w))
    (feasibleBool FY Y v c (offRootComponent FY Y v (Y v) c u))
    (feasibleBool FY Y v c (offRootComponent FY Y v (Y v) c w))
    (picksFirst FX X v u c) (picksFirst FY Y v u c) hX.1 hY.1
  unfold flexibleFormula at hbound
  have hNne : (rootNeighbours FX X v c).Nonempty := by rw [hN]; exact insert_nonempty _ _
  rw [perColourCharge, if_pos hNne, offRootCharge_two_distinct h hca hcb huw hN hAX hBY,
    hX.2.1, hY.2.1, hX.2.2.1, hX.2.2.2, hY.2.2.1, hY.2.2.2]
  linarith

theorem perColourCharge_le_of_two {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b)
    (hav : c ∈ FX.list v) (hm : (rootNeighbours FX X v c).card = 2) :
    perColourCharge h hca hcb ≤ 8 / 3 := by
  obtain ⟨u, w, huw, hN⟩ := card_eq_two.mp hm
  by_cases hAX : offRootComponent FX X v (X v) c u = offRootComponent FX X v (X v) c w
  · exact perColourCharge_le_two_shared_left h hca hcb huw hN hAX
  · by_cases hBY : offRootComponent FY Y v (Y v) c u = offRootComponent FY Y v (Y v) c w
    · exact perColourCharge_le_two_shared_right h hca hcb huw hN hBY
    · exact perColourCharge_le_two_distinct h hca hcb hav huw hN hAX hBY

/-- The complete regular-colour charge bound for actual root-local graph
components, including empty, blocked, exceptional, and high-multiplicity
cases. Its hypotheses do not include a local numerical charge inequality. -/
theorem perColourCharge_le {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b c : C} (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    perColourCharge h hca hcb ≤ (11 / 6 : ℝ) * (rootNeighbours FX X v c).card -
      if c ∈ FX.list v then 1 else 0 := by
  by_cases hav : c ∈ FX.list v
  · rw [if_pos hav]
    by_cases hzero : (rootNeighbours FX X v c).card = 0
    · have hn : ¬ (rootNeighbours FX X v c).Nonempty := by
        simpa only [card_eq_zero, not_nonempty_iff_eq_empty] using hzero
      simp only [perColourCharge, hn, ↓reduceIte, hav, hzero, CharP.cast_eq_zero, mul_zero,
          zero_sub, Std.le_refl]
    · by_cases hone : (rootNeighbours FX X v c).card = 1
      · have hb := perColourCharge_le_of_one h hca hcb hav hone
        norm_num [hone]
        exact hb
      · by_cases htwo : (rootNeighbours FX X v c).card = 2
        · have hb := perColourCharge_le_of_two h hca hcb hav htwo
          norm_num [htwo]
          exact hb
        · simpa only [if_pos hav] using perColourCharge_le_of_three_le h hca hcb (by omega)
  · simpa only [if_neg hav, sub_zero] using perColourCharge_le_of_unavailable h hca hcb hav

end
end ZeroFreeness.RegularColourCharge

end -- module ZeroFreeness.Coupling.Vigoda.RegularColourTwo

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardChargeSum =====
section

/-! Sum the proved actual colour charges into the conditional hard budget. -/
namespace ZeroFreeness
open PottsCI PottsCI.Vigoda RootComponentGeometry
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [Fintype C]

def unionRootNeighbours (FX FY : HardListInstance V C) (X : V → C) (v : V) (c : C) :
    Finset V := ((FX.graph ⊔ FY.graph).neighborFinset v).filter (fun w => X w = c)

omit [Fintype C] in
lemma mem_unionRootNeighbours (FX FY : HardListInstance V C) (X : V → C) (v w : V) (c : C) :
    w ∈ unionRootNeighbours FX FY X v c ↔
      (FX.graph.Adj v w ∨ FY.graph.Adj v w) ∧ X w = c := by
  simp only [unionRootNeighbours, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
    SimpleGraph.sup_adj]

omit [Fintype C] in
lemma unionRootNeighbours_first
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    unionRootNeighbours FX FY X v a = rootNeighbours FY Y v a := by
  ext w
  rw [mem_unionRootNeighbours, mem_rootNeighbours]
  constructor
  · rintro ⟨he | he, hc⟩
    · exact (h.properX.1 v w he (h.X_root.trans hc.symm)).elim
    · exact ⟨he, (h.agree_off_root w he.ne.symm).symm.trans hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨Or.inr he, (h.agree_off_root w he.ne.symm).trans hc⟩

omit [Fintype C] in
lemma unionRootNeighbours_second
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    unionRootNeighbours FX FY X v b = rootNeighbours FX X v b := by
  ext w
  rw [mem_unionRootNeighbours, mem_rootNeighbours]
  constructor
  · rintro ⟨he | he, hc⟩
    · exact ⟨he, hc⟩
    · have hy : Y w = b := (h.agree_off_root w he.ne.symm).symm.trans hc
      exact (h.properY.1 v w he (h.Y_root.trans hy.symm)).elim
  · rintro ⟨he, hc⟩
    exact ⟨Or.inl he, hc⟩

omit [Fintype C] in
lemma unionRootNeighbours_regular
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b c : C}
    (h : RootLocalPair FX FY X Y v a b) (hca : c ≠ a) (hcb : c ≠ b) :
    unionRootNeighbours FX FY X v c = rootNeighbours FX X v c := by
  ext w
  rw [mem_unionRootNeighbours, mem_rootNeighbours]
  constructor
  · rintro ⟨he | he, hc⟩
    · exact ⟨he, hc⟩
    · exact ⟨(h.regular_root_edge_iff w c he.ne.symm hc hca hcb).mpr he, hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨Or.inl he, hc⟩

lemma sum_unionRootNeighbours_card (FX FY : HardListInstance V C)
    (X : V → C) (v : V) :
    ∑ c : C, (unionRootNeighbours FX FY X v c).card = (FX.graph ⊔ FY.graph).degree v := by
  exact (Finset.card_eq_sum_card_fiberwise (f := X)
    (s := (FX.graph ⊔ FY.graph).neighborFinset v) (t := Finset.univ) (by simp only [SimpleGraph.neighborFinset_sup,
        Finset.coe_union, SimpleGraph.coe_neighborFinset, Finset.coe_univ, Set.mapsTo_univ])).symm

variable [Nonempty V] [Nonempty C]

def hardColourCharge {FX FY : HardListInstance V C} {X Y : V → C}
    {v : V} {a b : C} (h : RootLocalPair FX FY X Y v a b) (c : C) : ℝ :=
  if hca : c = a then rootColourCharge FX FY X Y v
  else if hcb : c = b then rootColourCharge FY FX Y X v
  else RegularColourCharge.perColourCharge h hca hcb

theorem hardColourCharge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) (c : C) :
    hardColourCharge h c ≤ (11 / 6 : ℝ) * (unionRootNeighbours FX FY X v c).card -
      if c ∈ FX.list v ∩ FY.list v then 1 else 0 := by
  have hXa : a ∈ FX.list v := by simpa only [h.X_root] using h.properX.2 v
  have hYb : b ∈ FY.list v := by simpa only [h.Y_root] using h.properY.2 v
  by_cases hca : c = a
  · subst c
    rw [hardColourCharge, dif_pos rfl]
    simpa only [unionRootNeighbours_first h,
      Finset.mem_inter, hXa, true_and] using rootColourCharge_le h
  · by_cases hcb : c = b
    · subst c
      rw [hardColourCharge, dif_neg hca, dif_pos rfl]
      simpa only [unionRootNeighbours_second h,
        Finset.mem_inter, hYb, and_true] using rootColourCharge_le h.symm
    · have hc : (c ∈ FX.list v ∧ c ∈ FY.list v) ↔ c ∈ FX.list v :=
        ⟨And.left, fun hc => ⟨hc, (h.root_list_regular_iff c hca hcb).mp hc⟩⟩
      simpa only [hardColourCharge, dif_neg hca, dif_neg hcb, unionRootNeighbours_regular h hca hcb,
        Finset.mem_inter, hc] using RegularColourCharge.perColourCharge_le h hca hcb

/-- All colour-charge estimates combine to the exact union-degree and
common-list budget required by the paper's conditional hard estimate. -/
theorem sum_hardColourCharge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ∑ c : C, hardColourCharge h c ≤
      (11 / 6 : ℝ) * (FX.graph ⊔ FY.graph).degree v -
        ((FX.list v ∩ FY.list v).card : ℝ) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hardColourCharge_le h c)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_unionRootNeighbours_card] at hb
  have hs : (∑ c : C, if c ∈ FX.list v ∩ FY.list v then (1 : ℝ) else 0) =
      ((FX.list v ∩ FY.list v).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hs] at hb
  exact hb

theorem sum_hardColourCharge_eq
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    ∑ c : C, hardColourCharge h c =
      rootColourCharge FX FY X Y v + rootColourCharge FY FX Y X v +
        ∑ c : {c : C // c ≠ a ∧ c ≠ b},
          RegularColourCharge.perColourCharge h c.property.1 c.property.2 := by
  have heach (c : C) : hardColourCharge h c =
      (if c = a then rootColourCharge FX FY X Y v else 0) +
      (if c = b then rootColourCharge FY FX Y X v else 0) +
      (if c ≠ a ∧ c ≠ b then hardColourCharge h c else 0) := by
    by_cases hca : c = a
    · subst c
      simp only [hardColourCharge, ↓reduceDIte, ↓reduceIte, h.colours_ne, add_zero, ne_eq,
          not_true_eq_false, not_false_eq_true, and_true]
    · by_cases hcb : c = b
      · subst c
        simp only [hardColourCharge, hca, ↓reduceDIte, ↓reduceIte, zero_add, ne_eq,
            not_false_eq_true, not_true_eq_false, and_false, add_zero]
      · simp only [hca, ↓reduceIte, hcb, add_zero, ne_eq, not_false_eq_true, and_self, zero_add]
  have hreg : (∑ c : {c : C // c ≠ a ∧ c ≠ b},
        RegularColourCharge.perColourCharge h c.property.1 c.property.2) =
      ∑ c : C, if c ≠ a ∧ c ≠ b then hardColourCharge h c else 0 := by
    calc
      _ = ∑ c : {c : C // c ≠ a ∧ c ≠ b}, hardColourCharge h c.val := by
        apply Finset.sum_congr rfl
        intro c _
        simp only [hardColourCharge, dif_neg c.property.1, dif_neg c.property.2]
      _ = ∑ c ∈ Finset.univ.filter (fun c => c ≠ a ∧ c ≠ b), hardColourCharge h c :=
        (Finset.sum_subtype _ (by simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            implies_true]) _).symm
      _ = _ := by rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun c _ => heach c)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hreg]

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardChargeSum

-- ===== transplanted module ZeroFreeness.Coupling.Vigoda.HardCouplingCost =====
section

/-!
# The actual conditional hard coupling bound

The full matrix contains the common moves, every regular-colour matching,
and the two root-colour matchings. All transition capacities, residual
support decompositions, and component cost bounds are already proved for
the actual hard kernels. This module sums their charges and completes the
remaining mass to a genuine coupling.
-/

namespace ZeroFreeness

open PottsCI PottsCI.FinDist PottsCI.Vigoda RegularColourCharge
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

/-- The actual full partial plan's completion charge is at most the sum
of the established per-colour charges in probability units. -/
theorem fullHard_charge_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    hamCompletionCharge (fullHardPartial h) X Y ≤
      (∑ c : C, hardColourCharge h c) / ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (c : RegularColour a b) _ => selectedRegular_charge_baseline_le h c.property.1 c.property.2)
  rw [Finset.sum_add_distrib] at hs
  have hb := common_hamCompletionCharge_partition h
  have hrX := rootBaseline_add_correction FX FY X Y v
  have hrY := rootBaseline_add_correction FY FX Y X v
  rw [fullHard_charge_eq, globalRegular_charge_eq, sum_hardColourCharge_eq,
    add_div, add_div, Finset.sum_div]
  linarith

/-- The completed actual coupling realizes the conditional hard budget.
No matching, capacity, support, or cost hypothesis is supplied. -/
theorem fullHardCoupling_cost_drift_le
    {FX FY : HardListInstance V C} {X Y : V → C} {v : V} {a b : C}
    (h : RootLocalPair FX FY X Y v a b) :
    (fullHardCoupling h).cost ham - 1 ≤
      ((11 / 6 : ℝ) * (FX.graph ⊔ FY.graph).degree v -
        ((FX.list v ∩ FY.list v).card : ℝ)) /
        ((Fintype.card V : ℝ) * Fintype.card C) := by
  have hcomplete := (fullHardPartial h).complete_cost_le_completionCharge hamDrift
    (ham X) (ham Y) (hamDrift_le_moves (rootLocal_ham_one h))
  rw [coupling_hamDrift_cost] at hcomplete
  have hc := (fullHard_charge_le h).trans
    (div_le_div_of_nonneg_right (sum_hardColourCharge_le h) (by positivity))
  exact hcomplete.trans hc

end
end ZeroFreeness

end -- module ZeroFreeness.Coupling.Vigoda.HardCouplingCost

/-! ## Part II: bridge from the repository definitions to the platform definitions -/

open Classical

namespace PottsCIZeroFree

section P410Bridge

set_option linter.unusedSectionVars false

variable {q : ℕ} {W : Type*} [Fintype W]

/-- The repository hard list instance `(W, E, L)` with Finset lists. -/
noncomputable def p410_inst (E : SimpleGraph W) (L : W → Set (Fin q)) :
    PottsCI.Vigoda.HardListInstance W (Fin q) where
  graph := E
  list := fun u => Finset.univ.filter (fun c => c ∈ L u)

lemma p410_mem_list (E : SimpleGraph W) (L : W → Set (Fin q)) (u : W) (c : Fin q) :
    c ∈ (p410_inst E L).list u ↔ c ∈ L u := by
  simp only [p410_inst, Finset.mem_filter, Finset.mem_univ, true_and]

lemma p410_isProper_iff (E : SimpleGraph W) (L : W → Set (Fin q)) (X : W → Fin q) :
    (p410_inst E L).IsProper X ↔ IsFeasible E L X := by
  unfold PottsCI.Vigoda.HardListInstance.IsProper IsFeasible
  simp only [p410_mem_list]
  rfl

lemma p410_vigoda (n : ℕ) : vigodaProfile n = PottsCI.Vigoda.vigodaMass n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- For a proper coloring the platform Kempe graph has exactly the alternating adjacency. -/
lemma p410_kempe_adj (E : SimpleGraph W) (X : W → Fin q)
    (hprop : ∀ u w, E.Adj u w → X u ≠ X w) (u : W) (c : Fin q) (x y : W) :
    (kempeGraph E X u c).Adj x y ↔ PottsCI.Vigoda.alternatingAdj E X (X u) c x y := by
  simp only [kempeGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj,
    PottsCI.Vigoda.alternatingAdj]
  constructor
  · rintro ⟨hE, -, h⟩
    have hxy := hprop x y hE
    refine ⟨hE, ?_⟩
    rcases h with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.trans h2.symm) hxy
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hxy
    · exact absurd (h2.trans h1.symm) hxy
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact absurd (h2.trans h1.symm) hxy
  · rintro ⟨hE, h⟩
    refine ⟨hE, hE.ne, Or.inl ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩

lemma p410_kempeComp (E : SimpleGraph W) (X : W → Fin q)
    (hprop : ∀ u w, E.Adj u w → X u ≠ X w) (u : W) (c : Fin q) :
    kempeComp E X u c = ↑(PottsCI.Vigoda.flipSet E X u c) := by
  have hrel : (kempeGraph E X u c).Adj = PottsCI.Vigoda.alternatingAdj E X (X u) c := by
    funext x y
    exact propext (p410_kempe_adj E X hprop u c x y)
  ext w
  simp only [kempeComp, Set.mem_ofPred_eq, Finset.mem_coe, PottsCI.Vigoda.mem_flipSet,
    SimpleGraph.reachable_iff_reflTransGen, hrel]

lemma p410_kempeSwap (E : SimpleGraph W) (X : W → Fin q)
    (hprop : ∀ u w, E.Adj u w → X u ≠ X w) (u : W) (c : Fin q) :
    kempeSwap E X u c =
      PottsCI.Vigoda.flipConfiguration X (PottsCI.Vigoda.flipSet E X u c) (X u) c := by
  funext w
  unfold kempeSwap
  rw [p410_kempeComp E X hprop u c]
  by_cases hw : w ∈ PottsCI.Vigoda.flipSet E X u c
  · rw [PottsCI.Vigoda.flipConfiguration_of_mem hw, if_pos (Finset.mem_coe.mpr hw)]
    by_cases hx : X w = X u
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx]
  · rw [PottsCI.Vigoda.flipConfiguration_of_not_mem hw,
      if_neg (fun h => hw (Finset.mem_coe.mp h))]

lemma p410_acceptProb (E : SimpleGraph W) (L : W → Set (Fin q)) (X : W → Fin q)
    (hX : IsFeasible E L X) (u : W) (c : Fin q) (hc : c ≠ X u) :
    acceptProb vigodaProfile E L X u c =
      PottsCI.Vigoda.acceptanceProbability (p410_inst E L) X u c := by
  have hcomp := p410_kempeComp E X hX.1 u c
  have hswap := p410_kempeSwap E X hX.1 u c
  have hallowed : PottsCI.Vigoda.flipAllowed (p410_inst E L)
      (PottsCI.Vigoda.flipSet (p410_inst E L).graph X u c)
      (PottsCI.Vigoda.flipConfiguration X (PottsCI.Vigoda.flipSet (p410_inst E L).graph X u c)
        (X u) c) ↔ ∀ w, kempeSwap E X u c w ∈ L w := by
    rw [hswap]
    unfold PottsCI.Vigoda.flipAllowed
    simp only [p410_mem_list]
    constructor
    · intro hS w
      by_cases hw : w ∈ PottsCI.Vigoda.flipSet E X u c
      · exact hS w hw
      · rw [PottsCI.Vigoda.flipConfiguration_of_not_mem hw]
        exact hX.2 w
    · intro hall w _
      exact hall w
  unfold acceptProb PottsCI.Vigoda.acceptanceProbability
  rw [if_neg hc]
  by_cases hA : ∀ w, kempeSwap E X u c w ∈ L w
  · rw [if_pos hA, if_pos (hallowed.mpr hA), hcomp, Set.ncard_coe_finset, p410_vigoda]
    rfl
  · rw [if_neg hA, if_neg (fun h => hA (hallowed.mp h))]

lemma p410_proposal (E : SimpleGraph W) (L : W → Set (Fin q)) (X : W → Fin q)
    (hX : IsFeasible E L X) (u : W) (c : Fin q) (Y : W → Fin q) :
    (PottsCI.Vigoda.proposalDistribution (p410_inst E L) X u c).w Y =
      acceptProb vigodaProfile E L X u c * (if Y = kempeSwap E X u c then 1 else 0) +
        (1 - acceptProb vigodaProfile E L X u c) * (if Y = X then 1 else 0) := by
  unfold PottsCI.Vigoda.proposalDistribution
  by_cases hc : c = X u
  · rw [if_pos hc]
    have h0 : acceptProb vigodaProfile E L X u c = 0 := by
      unfold acceptProb; rw [if_pos hc]
    rw [h0]
    unfold PottsCI.FinDist.pure
    dsimp only
    by_cases hY : Y = X
    · rw [if_pos hY, if_pos hY]
      ring
    · rw [if_neg hY, if_neg hY]
      ring
  · rw [if_neg hc]
    unfold PottsCI.Vigoda.twoPoint
    dsimp only
    rw [p410_acceptProb E L X hX u c hc, p410_kempeSwap E X hX.1 u c]
    have hg : (p410_inst E L).graph = E := rfl
    rw [hg]
    by_cases h1 : Y = PottsCI.Vigoda.flipConfiguration X
        (PottsCI.Vigoda.flipSet E X u c) (X u) c
    · by_cases h2 : Y = X
      · simp only [if_pos h1, if_pos h2]
        ring
      · simp only [if_pos h1, if_neg h2]
        ring
    · by_cases h2 : Y = X
      · simp only [if_neg h1, if_pos h2]
        ring
      · simp only [if_neg h1, if_neg h2]
        ring

/-- The repository hard step row equals the platform `flipKernel` row at a feasible state. -/
lemma p410_row [Nonempty W] [NeZero q] (E : SimpleGraph W) (L : W → Set (Fin q))
    (X : W → Fin q) (hX : IsFeasible E L X) (Y : W → Fin q) :
    (PottsCI.Vigoda.hardStep (p410_inst E L) X).w Y = flipKernel vigodaProfile E L X Y := by
  have hn : Fintype.card W ≠ 0 := Fintype.card_ne_zero
  unfold flipKernel
  rw [if_neg hn]
  unfold PottsCI.Vigoda.hardStep
  rw [PottsCI.FinDist.bind_w, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [p410_proposal E L X hX u c Y]
  congr 1
  simp only [PottsCI.FinDist.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [one_div]

lemma p410_ham (inst : DecidableEq (Fin q)) (σ σ' : W → Fin q) :
    ham σ σ' = @PottsCI.ham W (Fin q) _ inst σ σ' := by
  unfold ham PottsCI.ham PottsCI.hamCard
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [ne_eq, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]

/-- The repository transport cost minus one is the platform expected drift. -/
lemma p410_cost {μ ν : PottsCI.FinDist (W → Fin q)} (γ : PottsCI.FinDist.Coupling μ ν)
    (inst : DecidableEq (Fin q)) :
    γ.cost (@PottsCI.ham W (Fin q) _ inst) - 1 =
      ∑ p : (W → Fin q) × (W → Fin q), γ.w p.1 p.2 * (ham p.1 p.2 - 1) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, p410_ham inst]
  rw [γ.total_mass]
  rfl

end P410Bridge

end PottsCIZeroFree

namespace PottsCIZeroFree

section P410Main

set_option linter.unusedSectionVars false

variable {q : ℕ} {W : Type*} [Fintype W]

/-- The repository root-local pair, from the hypotheses of Proposition 4.10. -/
lemma p410_rootLocal (EX EY : SimpleGraph W)
    (LX LY : W → Set (Fin q)) (X Y : W → Fin q) (v : W) (a b : Fin q) (hXv : X v = a)
    (hYv : Y v = b) (hab : a ≠ b) (hagree : ∀ u, u ≠ v → X u = Y u)
    (hX : IsFeasible EX LX X) (hY : IsFeasible EY LY Y)
    (hEoff : ∀ u w, u ≠ v → w ≠ v → (EX.Adj u w ↔ EY.Adj u w))
    (hLoff : ∀ u, u ≠ v → LX u = LY u)
    (hEroot : ∀ u, X u ≠ a → X u ≠ b → (EX.Adj v u ↔ EY.Adj v u))
    (hLroot : ∀ c, c ≠ a → c ≠ b → (c ∈ LX v ↔ c ∈ LY v)) :
    PottsCI.Vigoda.RootLocalPair (p410_inst EX LX) (p410_inst EY LY) X Y v a b where
  X_root := hXv
  Y_root := hYv
  colours_ne := hab
  agree_off_root := hagree
  properX := (p410_isProper_iff EX LX X).mpr hX
  properY := (p410_isProper_iff EY LY Y).mpr hY
  offRoot_edge_iff := hEoff
  offRoot_list_eq := fun u hu => by
    ext c
    rw [p410_mem_list, p410_mem_list, hLoff u hu]
  regular_root_edge_iff := fun u c _ hXu hca hcb => by
    subst hXu
    exact hEroot u hca hcb
  root_list_regular_iff := fun c hca hcb => by
    rw [p410_mem_list, p410_mem_list]
    exact hLroot c hca hcb

lemma p410_neighbours_card (EX EY : SimpleGraph W)
    (LX LY : W → Set (Fin q)) (X Y : W → Fin q) (v : W)
    (hagree : ∀ u, u ≠ v → X u = Y u) (c : Fin q) :
    ((ZeroFreeness.unionRootNeighbours (p410_inst EX LX) (p410_inst EY LY) X v c).card : ℝ) =
      (Set.ncard {u | X u = c ∧ Y u = c ∧ (EX.Adj v u ∨ EY.Adj v u)} : ℝ) := by
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  rw [Finset.mem_coe, ZeroFreeness.mem_unionRootNeighbours]
  simp only [Set.mem_ofPred_eq]
  change ((EX.Adj v u ∨ EY.Adj v u) ∧ X u = c) ↔ _
  constructor
  · rintro ⟨hadj, hc⟩
    have huv : u ≠ v := by
      rcases hadj with h | h
      · exact h.ne.symm
      · exact h.ne.symm
    exact ⟨hc, (hagree u huv).symm.trans hc, hadj⟩
  · rintro ⟨hc, -, hadj⟩
    exact ⟨hadj, hc⟩

lemma p410_list_card (EX EY : SimpleGraph W)
    (LX LY : W → Set (Fin q)) (v : W) (inst : DecidableEq (Fin q)) :
    ((@Inter.inter (Finset (Fin q)) (@Finset.instInter (Fin q) inst)
      ((p410_inst EX LX).list v) ((p410_inst EY LY).list v)).card : ℝ) =
      (Set.ncard (LX v ∩ LY v) : ℝ) := by
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  rw [Finset.coe_inter, Set.mem_inter_iff, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe,
    p410_mem_list, p410_mem_list]

end P410Main

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q : ℕ) {W : Type*} [Fintype W] (EX EY : SimpleGraph W)
    (LX LY : W → Set (Fin q)) (X Y : W → Fin q) (v : W) (a b : Fin q) (hXv : X v = a)
    (hYv : Y v = b) (hab : a ≠ b) (hagree : ∀ u, u ≠ v → X u = Y u)
    (hX : IsFeasible EX LX X) (hY : IsFeasible EY LY Y)
    (hEoff : ∀ u w, u ≠ v → w ≠ v → (EX.Adj u w ↔ EY.Adj u w))
    (hLoff : ∀ u, u ≠ v → LX u = LY u)
    (hEroot : ∀ u, X u ≠ a → X u ≠ b → (EX.Adj v u ↔ EY.Adj v u))
    (hLroot : ∀ c, c ≠ a → c ≠ b → (c ∈ LX v ↔ c ∈ LY v)) :
    ∃ π : (W → Fin q) × (W → Fin q) → ℝ,
      MarkovMixing.IsCoupling (flipKernel vigodaProfile EX LX X)
        (flipKernel vigodaProfile EY LY Y) π ∧
      (Fintype.card W : ℝ) * q * ∑ p, π p * (ham p.1 p.2 - 1) ≤
        11 / 6 * ∑ c : Fin q,
            (Set.ncard {u | X u = c ∧ Y u = c ∧ (EX.Adj v u ∨ EY.Adj v u)} : ℝ) -
          (Set.ncard (LX v ∩ LY v) : ℝ) := by
  have : Nonempty W := ⟨v⟩
  have : NeZero q := ⟨fun hq => by subst hq; exact a.elim0⟩
  have h := p410_rootLocal EX EY LX LY X Y v a b hXv hYv hab hagree hX hY hEoff hLoff
    hEroot hLroot
  set γ := ZeroFreeness.fullHardCoupling h with hγ
  refine ⟨fun p => γ.w p.1 p.2, ⟨⟨fun p => γ.nonneg p.1 p.2, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [Fintype.sum_prod_type]
    exact γ.total_mass
  · intro x
    rw [← p410_row EX LX X hX x]
    exact γ.sum_row x
  · intro y
    rw [← p410_row EY LY Y hY y]
    exact γ.sum_col y
  · have hdrift := ZeroFreeness.fullHardCoupling_cost_drift_le h
    rw [← hγ] at hdrift
    rw [p410_cost γ _] at hdrift
    have hdeg := ZeroFreeness.sum_unionRootNeighbours_card (p410_inst EX LX) (p410_inst EY LY) X v
    have hdeg' : (((p410_inst EX LX).graph ⊔ (p410_inst EY LY).graph).degree v : ℝ) =
        ∑ c : Fin q, (Set.ncard {u | X u = c ∧ Y u = c ∧ (EX.Adj v u ∨ EY.Adj v u)} : ℝ) := by
      rw [← hdeg, Nat.cast_sum]
      exact Finset.sum_congr rfl (fun c _ => p410_neighbours_card EX EY LX LY X Y v hagree c)
    rw [hdeg', p410_list_card EX EY LX LY v _, Fintype.card_fin] at hdrift
    have hN : (0 : ℝ) < (Fintype.card W : ℝ) * q := by
      have h1 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
      have h2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      positivity
    rw [le_div_iff₀ hN] at hdrift
    linarith
