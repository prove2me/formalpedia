-- Prove2me | solution 1 for InflMaxAdapt.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:11:39.077701+00:00
-- url     : https://prove2.me/submissions/c1443157-d850-4abb-b5aa-d805e7c087ef

import Mathlib
import Definitions.hex_22.hex_72.Def_InflMaxAdapt_edgeProb
import Definitions.hex_87.hex_83.Def_InflMaxAdapt_ConnSet
import Theorems.hex_f8.hex_34.Thm_OAI_HyperedgeComparison_joint_comparison_of_lt_one

open MeasureTheory ProbabilityTheory Filter Topology

namespace IMAEq4

open InflMaxAdapt OAI.HyperedgeComparison

/-- Indicator configuration of a finite set of open labels. -/
def ind {E : Type} [DecidableEq E] (F : Finset E) : E → Bool := fun e => decide (e ∈ F)

/-- Configurations `E → Bool` correspond to finite sets of open labels. -/
def cfgEquiv (E : Type) [Fintype E] [DecidableEq E] : Finset E ≃ (E → Bool) where
  toFun F := ind F
  invFun ω := Finset.univ.filter fun e => ω e = true
  left_inv F := by ext e; simp [ind]
  right_inv ω := by funext e; simp [ind]

/-- The singleton mass of the product Bernoulli law. -/
lemma law_real_singleton {E : Type} [Fintype E] (p : E → Set.Icc (0 : ℝ) 1) (ω : E → Bool) :
    (law p).real {ω} = ∏ e, if ω e then (p e : ℝ) else 1 - p e := by
  unfold law
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← measureReal_def]
  classical
  rw [bernoulliMeasure_real_apply _ (MeasurableSet.singleton _)]
  cases h : ω e <;> simp [unitInterval.coe_symm_eq]

/-- Bridge: `eventProb` as a finite sum over sets of open labels. -/
lemma eventProb_eq_sum {E : Type} [Fintype E] [DecidableEq E] (p : E → Set.Icc (0 : ℝ) 1)
    (P : (E → Bool) → Prop) :
    eventProb p P = ∑ F : Finset E,
      (∏ e, if ind F e then (p e : ℝ) else 1 - p e) * (by classical exact if P (ind F) then 1 else 0) := by
  classical
  unfold eventProb
  rw [integral_fintype Integrable.of_finite]
  rw [← (cfgEquiv E).sum_comp]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [smul_eq_mul, law_real_singleton]
  rfl

lemma prod_ind {E : Type} [Fintype E] [DecidableEq E] (q : E → ℝ) (F : Finset E) :
    (∏ e, if ind F e then q e else 1 - q e) = (∏ e ∈ F, q e) * ∏ e ∈ Finset.univ \ F, (1 - q e) := by
  rw [Finset.prod_ite]
  congr 2
  · ext e; simp [ind]
  · ext e; simp [ind]

/-- The hypergraph whose hyperedges are the unordered pairs. -/
def pairH (V : Type) : Hypergraph V (Sym2 V) := fun e => {x | x ∈ e}

lemma connected_iff {V : Type} [DecidableEq V] (F : Finset (Sym2 V)) (x y : V) :
    Connected (pairH V) (ind F) ∅ x y ↔ Conn F x y := by
  classical
  unfold Conn Connected
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    refine Relation.ReflTransGen.lift' (p := (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Adj) id (fun a b hab => ?_) _ _ h
    obtain ⟨e, he, -, ha, hb⟩ := hab
    by_cases hne : a = b
    · subst hne; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      have : e = s(a, b) := (Sym2.mem_and_mem_iff hne).1 ⟨ha, hb⟩
      subst this
      simp only [ind, decide_eq_true_eq] at he
      exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨he, hne⟩
  · intro h
    refine Relation.ReflTransGen.mono (p := Adj (pairH V) (ind F) ∅) (fun a b hab => ?_) _ _ h
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    refine ⟨s(a, b), ?_, Set.disjoint_empty _, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    simpa [ind] using hab.1

lemma meets_iff {V : Type} [DecidableEq V] (F : Finset (Sym2 V)) (x : V) (T : Finset V) :
    Meets (pairH V) (ind F) ∅ x (T : Set V) ↔ ConnSet F x T := by
  unfold Meets ConnSet
  simp only [Finset.mem_coe, connected_iff]

lemma meets_single_iff {V : Type} [DecidableEq V] (F : Finset (Sym2 V)) (x v : V) :
    Meets (pairH V) (ind F) ∅ x ({v} : Set V) ↔ Conn F x v := by
  unfold Meets
  simp [connected_iff]

lemma eventProb_eq_edgeProb {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (P : (Sym2 V → Bool) → Prop) (ev : Finset (Sym2 V) → Prop)
    (h : ∀ F, P (ind F) ↔ ev F) :
    eventProb (fun e => (⟨q e, hq e⟩ : Set.Icc (0 : ℝ) 1)) P = edgeProb q ev := by
  classical
  rw [eventProb_eq_sum]
  unfold edgeProb edgeWeight
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [prod_ind (fun e => q e)]
  by_cases hF : ev F
  · rw [if_pos ((h F).2 hF), if_pos hF, mul_one]
  · rw [if_neg (fun h' => hF ((h F).1 h')), if_neg hF, mul_zero]

lemma edgeWeight_nonneg' {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (E : Finset (Sym2 V)) : 0 ≤ edgeWeight q E := by
  unfold edgeWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => (hq e).1)
    (Finset.prod_nonneg fun e _ => by linarith [(hq e).2])

lemma edgeProb_mono' {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ev ev' : Finset (Sym2 V) → Prop) (h : ∀ E, ev E → ev' E) :
    edgeProb q ev ≤ edgeProb q ev' := by
  classical
  unfold edgeProb
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hE : ev E
  · rw [if_pos hE, if_pos (h E hE)]
  · rw [if_neg hE]; split_ifs
    · exact edgeWeight_nonneg' q hq E
    · exact le_rfl

/-- Eq. (4) for edge probabilities strictly below one, from the hyperedge comparison theorem. -/
lemma eq4_lt {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hq1 : ∀ e, q e < 1) (u v : V) (T : Finset V)
    (hT : T.Nonempty) :
    edgeProb q (fun E => ConnSet E u T) * T.inf' hT (fun t => edgeProb q (fun E => Conn E t v))
      ≤ edgeProb q (fun E => Conn E u v) := by
  set p : Sym2 V → Set.Icc (0 : ℝ) 1 := fun e => ⟨q e, hq e⟩ with hp
  set b := T.inf' hT (fun t => edgeProb q (fun E => Conn E t v))
  have hb : ∀ a ∈ (T : Set V), b ≤ eventProb p (fun ω => Meets (pairH V) ω ∅ a ({v} : Set V)) := by
    intro a ha
    rw [eventProb_eq_edgeProb q hq _ (fun E => Conn E a v) (fun F => meets_single_iff F a v)]
    exact Finset.inf'_le _ ha
  have key := joint_comparison_of_lt_one (pairH V) p (fun e => hq1 e) u (T : Set V) {v} b hb
  rw [eventProb_eq_edgeProb q hq _ (fun E => ConnSet E u T) (fun F => meets_iff F u T),
    eventProb_eq_edgeProb q hq _ (fun E => ConnSet E u T ∧ Conn E u v)
      (fun F => and_congr (meets_iff F u T) (meets_single_iff F u v))] at key
  rw [mul_comm]
  exact key.trans (edgeProb_mono' q hq _ _ fun E h => h.2)

lemma continuous_edgeProb {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (ev : Finset (Sym2 V) → Prop) : Continuous fun t : ℝ => edgeProb (fun e => t * q e) ev := by
  classical
  unfold edgeProb edgeWeight
  refine continuous_finsetSum _ fun E _ => ?_
  split_ifs
  · fun_prop
  · exact continuous_const

end IMAEq4

open IMAEq4 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (u v : V) (T : Finset V) (hT : T.Nonempty) :
    edgeProb q (fun E => Conn E u v) ≥
      edgeProb q (fun E => ConnSet E u T) * T.inf' hT (fun t => edgeProb q (fun E => Conn E t v)) := by
  let φ : ℝ → ℝ := fun t => edgeProb (fun e => t * q e) (fun E => Conn E u v) -
    edgeProb (fun e => t * q e) (fun E => ConnSet E u T) *
      T.inf' hT (fun s => edgeProb (fun e => t * q e) (fun E => Conn E s v))
  have hφ : Continuous φ := by
    refine (continuous_edgeProb q _).sub ((continuous_edgeProb q _).mul ?_)
    exact Continuous.finset_inf'_apply hT fun s _ => continuous_edgeProb q _
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 ≤ φ t := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hqt : ∀ e, 0 ≤ t * q e ∧ t * q e ≤ 1 := fun e =>
      ⟨mul_nonneg ht.1.le (hq e).1, by nlinarith [(hq e).1, (hq e).2, ht.1, ht.2]⟩
    have hqt1 : ∀ e, t * q e < 1 := fun e => by nlinarith [(hq e).1, (hq e).2, ht.1, ht.2]
    have := eq4_lt (fun e => t * q e) hqt hqt1 u v T hT
    simp only [φ]
    linarith
  have h1 : 0 ≤ φ 1 :=
    ge_of_tendsto ((hφ.tendsto 1).mono_left nhdsWithin_le_nhds) hev
  simp only [φ, one_mul] at h1
  show _ ≤ _
  linarith
