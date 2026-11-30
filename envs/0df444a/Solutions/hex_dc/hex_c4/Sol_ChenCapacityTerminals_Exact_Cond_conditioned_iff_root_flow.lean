-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.conditioned_iff_root_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:28.675124+00:00
-- url     : https://prove2.me/submissions/86ad19b1-4a02-4a68-8555-e015eadffbcc

import Theorems.hex_ca.hex_66.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_flow_test
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace CCTCondB

open Finset

/-- weights are nonnegative on a valid network -/
lemma weight_nonneg (G : Network) (hV : G.Valid) (A C : Finset ℕ) : 0 ≤ weight G A C := by
  unfold weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact (hV e he).2.2
  · exact le_refl 0

/-- the pair-aggregated flow network on the vertex subtype -/
noncomputable def flowNet (G : Network) (hV : G.Valid) :
    FlowsNetworks.MaxFlow.Network G.vertices where
  arcs := univ.filter fun p => p.1 ≠ p.2
  loopless := fun p hp => (mem_filter.mp hp).2
  cap := fun u v => weight G {u.1} {v.1}
  cap_nonneg := fun _ _ => weight_nonneg G hV _ _

/-- list-level cut identity -/
lemma list_bridge (V : Finset ℕ) (X : Finset V) (l : List Arc)
    (hl : ∀ e ∈ l, e.tail ∈ V ∧ e.head ∈ V ∧ e.tail ≠ e.head) :
    ((univ.filter fun p : V × V => p.1 ≠ p.2).filter fun p => p.1 ∈ Xᶜ ∧ p.2 ∈ X).sum
        (fun p => (l.map fun e => if e.tail ∈ ({p.1.1} : Finset ℕ) ∧ e.head ∈ ({p.2.1} : Finset ℕ)
          then e.capacity else 0).sum) =
      (l.map fun e => if e.tail ∈ V \ X.map (Function.Embedding.subtype _) ∧
          e.head ∈ X.map (Function.Embedding.subtype _) then e.capacity else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))]
    congr 1
    obtain ⟨htV, hhV, hne⟩ := hl e (List.mem_cons_self ..)
    let p0 : V × V := (⟨e.tail, htV⟩, ⟨e.head, hhV⟩)
    have hcond : ∀ p : V × V, (e.tail ∈ ({p.1.1} : Finset ℕ) ∧ e.head ∈ ({p.2.1} : Finset ℕ)) ↔
        p0 = p := by
      intro p
      simp only [mem_singleton, p0, Prod.ext_iff, Subtype.ext_iff]
    simp_rw [hcond]
    rw [sum_ite_eq]
    apply if_congr _ rfl rfl
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_sdiff, mem_map,
      Function.Embedding.subtype_apply, p0]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨⟨htV, ?_⟩, ⟨_, h2, rfl⟩⟩
      rintro ⟨x, hx, hxe⟩
      apply h1
      have : x = ⟨e.tail, htV⟩ := Subtype.ext hxe
      rwa [← this]
    · rintro ⟨⟨-, h1⟩, ⟨x, hx, hxe⟩⟩
      refine ⟨fun h => hne (congrArg Subtype.val h), fun h => h1 ⟨_, h, rfl⟩, ?_⟩
      have : x = ⟨e.head, hhV⟩ := Subtype.ext hxe
      rwa [← this]

lemma cut_bridge (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (X : Finset G.vertices) :
    FlowsNetworks.MaxFlow.arcSum (flowNet G hV) (flowNet G hV).cap Xᶜ X =
      cut G (X.map (Function.Embedding.subtype _)) := by
  unfold FlowsNetworks.MaxFlow.arcSum FlowsNetworks.MaxFlow.arcsBetween cut weight
  simp only [flowNet]
  exact list_bridge G.vertices X G.arcs
    (fun e he => ⟨(hV e he).1, (hV e he).2.1, hloop e he⟩)


lemma weight_diag (G : Network) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (v : ℕ) :
    weight G {v} {v} = 0 := by
  unfold weight
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [mem_singleton] at h1 h2
  exact hloop e he (h1.trans h2.symm)

end CCTCondB

open Finset

open CCTCondB in
theorem solution (G : Network) (r : ℕ) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hr : r ∈ G.vertices) (b : ℕ → ℕ) (η : ℝ) (hη : 0 ≤ η) :
    -- G is conditioned at rate η for the masses b ...
    Conditioned G r b η ↔
    -- ... iff one flow from the root, bounded by the pair capacities, delivers η b(v)
    -- to every nonroot vertex v
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      ∀ v ∈ G.vertices \ {r},
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = η * b v := by
  classical
  set F := flowNet G hV
  let q : G.vertices := ⟨r, hr⟩
  have htest := Cond.conditioning_flow_test F q (fun v => (b v.1 : ℝ)) (fun v => Nat.cast_nonneg _) η hη
  -- the cut condition on the subtype is exactly Conditioned
  have hcut : (∀ X : Finset G.vertices, q ∉ X →
      η * (X.sum fun v => (b v.1 : ℝ)) ≤ FlowsNetworks.MaxFlow.arcSum F F.cap Xᶜ X) ↔
      Conditioned G r b η := by
    constructor
    · intro h X hX
      have hXV : X ⊆ G.vertices := fun x hx => (mem_sdiff.mp (hX hx)).1
      have hq : q ∉ X.subtype (· ∈ G.vertices) := by
        rw [mem_subtype]
        exact fun hrX => (mem_sdiff.mp (hX hrX)).2 (mem_singleton_self r)
      have := h _ hq
      rw [cut_bridge G hV hloop, subtype_map_of_mem hXV] at this
      have hm : (X.subtype (· ∈ G.vertices)).sum (fun v => (b v.1 : ℝ)) = (mass b X : ℝ) := by
        unfold mass
        push_cast
        rw [← sum_subtype_map_embedding (g := fun v => (b v : ℝ)) (fun _ _ => rfl),
          subtype_map_of_mem hXV]
      rw [hm] at this
      exact this
    · intro h X hqX
      rw [cut_bridge G hV hloop]
      have hsub : X.map (Function.Embedding.subtype _) ⊆ G.vertices \ {r} := by
        intro v hv
        rw [mem_map] at hv
        obtain ⟨x, hx, rfl⟩ := hv
        rw [mem_sdiff, mem_singleton]
        refine ⟨x.2, fun hxr => hqX ?_⟩
        have : x = q := Subtype.ext hxr
        rwa [← this]
      have := h _ hsub
      unfold mass at this
      rw [sum_map] at this
      push_cast at this
      exact this
  -- flows on the subtype correspond to flows on ℕ × ℕ
  have hfull : ∀ (g' : G.vertices → G.vertices → ℝ), FlowsNetworks.MaxFlow.SupportedOnArcs F g' →
      ∀ P : G.vertices × G.vertices → Prop, [DecidablePred P] →
        ((F.arcs.filter P).sum fun p => g' p.1 p.2) = (univ.filter P).sum fun p => g' p.1 p.2 := by
    intro g' hsupp P _
    apply sum_subset
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p hp hpn
      apply hsupp
      intro hpa
      exact hpn (mem_filter.mpr ⟨hpa, (mem_filter.mp hp).2⟩)
  have hnet : ∀ (g' : G.vertices → G.vertices → ℝ), FlowsNetworks.MaxFlow.SupportedOnArcs F g' →
      ∀ w : G.vertices, -FlowsNetworks.MaxFlow.netFlowOut F g' w =
        (univ.sum fun u => g' u w) - univ.sum fun u => g' w u := by
    intro g' hsupp w
    unfold FlowsNetworks.MaxFlow.netFlowOut
    rw [hfull g' hsupp, hfull g' hsupp, sum_filter, sum_filter, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have h1 : (univ.sum fun x : G.vertices => univ.sum fun y : G.vertices =>
        if (x, y).2 = w then g' (x, y).1 (x, y).2 else 0) = univ.sum fun u => g' u w := by
      apply sum_congr rfl
      intro u _
      simp
    have h2 : (univ.sum fun x : G.vertices => univ.sum fun y : G.vertices =>
        if (x, y).1 = w then g' (x, y).1 (x, y).2 else 0) = univ.sum fun u => g' w u := by
      simp
    rw [h1, h2]
    ring
  rw [← hcut, htest]
  constructor
  · rintro ⟨g', hsupp, hbd, hbal⟩
    let g : ℕ → ℕ → ℝ := fun u v =>
      if h : u ∈ G.vertices ∧ v ∈ G.vertices then g' ⟨u, h.1⟩ ⟨v, h.2⟩ else 0
    refine ⟨g, ?_, ?_⟩
    · intro u v
      by_cases h : u ∈ G.vertices ∧ v ∈ G.vertices
      · simp only [g, dif_pos h]
        by_cases huv : (⟨u, h.1⟩ : G.vertices) = ⟨v, h.2⟩
        · have : ((⟨u, h.1⟩ : G.vertices), (⟨v, h.2⟩ : G.vertices)) ∉ F.arcs := by
            simp [F, flowNet, huv]
          rw [hsupp _ _ this]
          exact ⟨le_refl 0, weight_nonneg G hV _ _⟩
        · have : ((⟨u, h.1⟩ : G.vertices), (⟨v, h.2⟩ : G.vertices)) ∈ F.arcs := by
            simp [F, flowNet, huv]
          exact hbd _ this
      · simp only [g, dif_neg h]
        exact ⟨le_refl 0, weight_nonneg G hV _ _⟩
    · intro v hv
      have hvV : v ∈ G.vertices := (mem_sdiff.mp hv).1
      have hvq : (⟨v, hvV⟩ : G.vertices) ≠ q := by
        intro h
        exact (mem_sdiff.mp hv).2 (mem_singleton.mpr (congrArg Subtype.val h))
      have hb := hbal ⟨v, hvV⟩ hvq
      rw [hnet g' hsupp] at hb
      have hin : (G.vertices.sum fun u => g u v) = univ.sum fun u : G.vertices => g' u ⟨v, hvV⟩ := by
        rw [← sum_coe_sort G.vertices]
        apply sum_congr rfl
        intro u _
        simp only [g, dif_pos (And.intro u.2 hvV)]
      have hout : (G.vertices.sum fun w => g v w) = univ.sum fun w : G.vertices => g' ⟨v, hvV⟩ w := by
        rw [← sum_coe_sort G.vertices]
        apply sum_congr rfl
        intro w _
        simp only [g, dif_pos (And.intro hvV w.2)]
      rw [hin, hout, hb]
  · rintro ⟨g, hbd, hbal⟩
    let g' : G.vertices → G.vertices → ℝ := fun u v => if u = v then 0 else g u.1 v.1
    have hsupp : FlowsNetworks.MaxFlow.SupportedOnArcs F g' := by
      intro x y hxy
      simp only [g']
      rw [if_pos]
      by_contra hne
      exact hxy (by simp [F, flowNet, hne])
    refine ⟨g', hsupp, ?_, ?_⟩
    · intro p hp
      have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
      simp only [g', if_neg hne]
      exact hbd _ _
    · intro w hw
      rw [hnet g' hsupp]
      have hwr : w.1 ∈ G.vertices \ {r} := by
        rw [mem_sdiff, mem_singleton]
        exact ⟨w.2, fun h => hw (Subtype.ext h)⟩
      have hdiag : ∀ u v : G.vertices, g' u v = g u.1 v.1 := by
        intro u v
        simp only [g']
        split_ifs with h
        · subst h
          have := hbd u.1 u.1
          rw [weight_diag G hloop] at this
          linarith [this.1, this.2]
        · rfl
      simp only [hdiag]
      rw [sum_coe_sort G.vertices (fun u => g u w.1), sum_coe_sort G.vertices (fun u => g w.1 u)]
      exact hbal w.1 hwr
