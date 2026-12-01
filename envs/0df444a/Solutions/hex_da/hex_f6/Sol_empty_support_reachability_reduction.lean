-- Prove2me | solution 1 for empty_support_reachability_reduction
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T21:51:38.873782+00:00
-- url     : https://prove2.me/submissions/b7b57d0b-2b1f-4f3e-977f-900a5f64ca54

import Definitions.hex_49.hex_27.Def_T69P06EmptySupportDAG


set_option autoImplicit false

namespace EmptySupportDAG

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem suffixes_self (xs : List V) : xs ∈ suffixes xs := by
  induction xs with
  | nil => simp [suffixes]
  | cons x xs ih => simp [suffixes]

/-- Every suffix of a list of suffixes is itself represented in that list. -/
theorem suffixes_tail_mem (xs ys : List V) (h : ys ∈ suffixes xs) :
    ys.tail ∈ suffixes xs := by
  induction xs with
  | nil =>
      simp [suffixes] at h ⊢
      subst ys
      simp
  | cons x xs ih =>
      simp only [suffixes, List.mem_cons] at h ⊢
      rcases h with h | h
      · subst ys
        right
        exact suffixes_self xs
      · right
        exact ih h

private theorem entry_mem_nodes (G : InputDAG V) (v : V) :
    EncodedNode.entry v ∈ encodedNodeSet G := by
  simp [encodedNodeSet]

private theorem route_mem_nodes (G : InputDAG V) (v : V) (s : List V)
    (hs : s ∈ suffixes ((successors G v).drop 1)) (hlen : 2 ≤ s.length) :
    EncodedNode.route v s ∈ encodedNodeSet G := by
  simp only [encodedNodeSet, Finset.mem_union]
  left
  right
  simp only [Finset.mem_biUnion]
  refine ⟨v, Finset.mem_univ _, ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨s, ?_, rfl⟩
  constructor
  · simpa using hs
  · exact hlen


private theorem private_mem_nodes (G : InputDAG V) (v : V)
    (h : (successors G v).length = 1) :
    EncodedNode.privateOne v ∈ encodedNodeSet G := by
  simp [encodedNodeSet, h]

private theorem route_children_mem_nodes (G : InputDAG V) (v : V) (s : List V)
    (hs : s ∈ suffixes ((successors G v).drop 1)) (hlen : 2 ≤ s.length) :
    ∀ w ∈ binaryChildren v s, w ∈ encodedNodeSet G := by
  cases s with
  | nil => simp at hlen
  | cons a tail =>
    cases tail with
    | nil => simp at hlen
    | cons b rest =>
      intro w hw
      by_cases hrest : rest = []
      · subst rest
        simp [binaryChildren] at hw
        rcases hw with rfl | rfl
        · exact entry_mem_nodes G a
        · exact entry_mem_nodes G b
      · simp [binaryChildren, hrest] at hw
        rcases hw with rfl | rfl
        · exact entry_mem_nodes G a
        · apply route_mem_nodes G v (b :: rest)
          · have htail := suffixes_tail_mem ((successors G v).drop 1) (a :: b :: rest) hs
            simpa using htail
          · have hrestlen : 0 < rest.length := List.length_pos_iff.mpr hrest
            simp only [List.length_cons] at hlen ⊢
            omega

private theorem route_node_data (G : InputDAG V) (v : V) (s : List V)
    (hnode : EncodedNode.route v s ∈ encodedNodeSet G) :
    s ∈ suffixes ((successors G v).drop 1) ∧ 2 ≤ s.length := by
  simp only [encodedNodeSet, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hnode
  rcases hnode with (⟨a, heq⟩ | ⟨x, t, hfilter, heq⟩) | ⟨a, hlen, heq⟩
  · cases heq
  · cases heq
    simpa using hfilter
  · cases heq

theorem encodedCircuit_wellFormed (G : InputDAG V) :
    (encodedCircuit G).wellFormed := by
  intro u hu
  cases u with
  | entry v =>
      cases hs : successors G v with
      | nil =>
          simp [encodedCircuit, binaryChildren, hs]
      | cons a rest =>
          simp only [encodedCircuit, hs]
          cases rest with
          | nil =>
              refine ⟨EncodedNode.entry a, EncodedNode.privateOne v, rfl,
                entry_mem_nodes G a, private_mem_nodes G v (by simp [hs]), rfl, rfl⟩
          | cons b rest2 =>
              by_cases hrest : rest2 = []
              · subst rest2
                refine ⟨EncodedNode.entry a, EncodedNode.entry b, rfl,
                  entry_mem_nodes G a, entry_mem_nodes G b, rfl, rfl⟩
              · refine ⟨EncodedNode.entry a, EncodedNode.route v (b :: rest2), ?_,
                  entry_mem_nodes G a, ?_, rfl, rfl⟩
                · simp [binaryChildren, hrest]
                · apply route_mem_nodes G v (b :: rest2)
                  · have hsuf : b :: rest2 ∈ suffixes (b :: rest2) := suffixes_self _
                    simpa [hs] using hsuf
                  · have hpos : 0 < rest2.length := List.length_pos_iff.mpr hrest
                    simp only [List.length_cons]
                    omega
  | route v s =>
      simp only [encodedCircuit]
      rcases route_node_data G v s hu with ⟨hs, hlen⟩
      cases s with
      | nil => simp at hlen
      | cons a tail =>
        cases tail with
        | nil => simp at hlen
        | cons b rest =>
          by_cases hrest : rest = []
          · subst rest
            refine ⟨EncodedNode.entry a, EncodedNode.entry b, rfl,
              entry_mem_nodes G a, entry_mem_nodes G b, rfl, rfl⟩
          · refine ⟨EncodedNode.entry a, EncodedNode.route v (b :: rest), ?_,
              entry_mem_nodes G a, ?_, rfl, rfl⟩
            · simp [binaryChildren, hrest]
            · apply route_mem_nodes G v (b :: rest)
              · exact suffixes_tail_mem _ _ hs
              · have hpos : 0 < rest.length := List.length_pos_iff.mpr hrest
                simp only [List.length_cons] at hlen ⊢
                omega
  | privateOne v =>
      simp only [encodedCircuit]
      have hu' : EncodedNode.privateOne v ∈ encodedNodeSet G := hu
      have hlen : (successors G v).length = 1 := by
        simp only [encodedNodeSet, Finset.mem_union, Finset.mem_image,
          Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
        rcases hu' with (⟨a, heq⟩ | ⟨x, t, hfilter, heq⟩) | ⟨a, ha, heq⟩
        · cases heq
        · cases heq
        · cases heq
          exact ha
      simp [encodedCircuit, hlen]


end EmptySupportDAG



namespace EmptySupportDAG

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem binaryChildren_length_le_two (v : V) (xs : List V) :
    (binaryChildren v xs).length ≤ 2 := by
  cases xs with
  | nil => simp [binaryChildren]
  | cons a rest =>
      cases rest with
      | nil => simp [binaryChildren]
      | cons b rest =>
          simp only [binaryChildren]
          split <;> simp

theorem encodedCircuit_children_length_le_two (G : InputDAG V) (u : EncodedNode V) :
    ((encodedCircuit G).children u).length ≤ 2 := by
  cases u with
  | entry v => exact binaryChildren_length_le_two v (successors G v)
  | route v suffix => exact binaryChildren_length_le_two v suffix
  | privateOne v => simp [encodedCircuit]

theorem encodedCircuit_edge_card_le_twice_nodes (G : InputDAG V) :
    (encodedCircuit G).edgeSet.card ≤ 2 * (encodedCircuit G).nodes.card := by
  classical
  unfold EncodedCircuit.edgeSet
  calc
    _ ≤ ∑ u ∈ (encodedCircuit G).nodes,
        (((encodedCircuit G).children u).toFinset.image fun v => (u, v)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ (encodedCircuit G).nodes, 2 := by
      apply Finset.sum_le_sum
      intro u hu
      calc
        _ ≤ ((encodedCircuit G).children u).toFinset.card := Finset.card_image_le
        _ ≤ ((encodedCircuit G).children u).length := List.toFinset_card_le _
        _ ≤ 2 := encodedCircuit_children_length_le_two G u
    _ = 2 * (encodedCircuit G).nodes.card := by simp [Nat.mul_comm]

theorem suffixes_long_count_le_length (xs : List V) :
    ((suffixes xs).filter (fun s => decide (2 ≤ s.length))).length ≤ xs.length := by
  induction xs with
  | nil => simp [suffixes]
  | cons a rest ih =>
      cases rest with
      | nil => simp [suffixes]
      | cons b tail =>
          simp only [suffixes, List.filter_cons, List.length_cons] at *
          split <;> simp_all [suffixes] <;> omega

theorem suffixes_long_finset_card_le_length (xs : List V) :
    ((suffixes xs).toFinset.filter fun s => 2 ≤ s.length).card ≤ xs.length := by
  classical
  have h : ((suffixes xs).filter (fun s => decide (2 ≤ s.length))).toFinset =
      ((suffixes xs).toFinset.filter fun s => 2 ≤ s.length) := by
    rw [List.toFinset_filter]
    simp
  rw [← h]
  exact (List.toFinset_card_le _).trans (suffixes_long_count_le_length xs)

theorem successors_length_sum (G : InputDAG V) :
    (∑ v : V, (successors G v).length) = G.edges.card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter G.edges (Finset.univ : Finset V) Prod.fst
  simpa [successors] using h

theorem routeNodes_card_le_edges (G : InputDAG V) :
    (((Finset.univ : Finset V).biUnion fun v =>
      ((suffixes ((successors G v).drop 1)).toFinset.filter fun s => 2 ≤ s.length).image
        fun s => EncodedNode.route v s)).card ≤ G.edges.card := by
  classical
  calc
    _ ≤ ∑ v : V,
        (((suffixes ((successors G v).drop 1)).toFinset.filter fun s => 2 ≤ s.length).image
          fun s => EncodedNode.route v s).card := Finset.card_biUnion_le
    _ ≤ ∑ v : V, (successors G v).length := by
      apply Finset.sum_le_sum
      intro v hv
      calc
        _ ≤ ((suffixes ((successors G v).drop 1)).toFinset.filter fun s => 2 ≤ s.length).card :=
          Finset.card_image_le
        _ ≤ ((successors G v).drop 1).length := suffixes_long_finset_card_le_length _
        _ ≤ (successors G v).length := by simp
    _ = G.edges.card := successors_length_sum G

theorem encodedCircuit_node_card_le (G : InputDAG V) :
    (encodedCircuit G).nodes.card ≤ 2 * Fintype.card V + G.edges.card := by
  classical
  let entries := (Finset.univ : Finset V).image EncodedNode.entry
  let routes := (Finset.univ : Finset V).biUnion fun v =>
    ((suffixes ((successors G v).drop 1)).toFinset.filter fun s => 2 ≤ s.length).image
      fun s => EncodedNode.route v s
  let privateConstants :=
    ((Finset.univ : Finset V).filter fun v => (successors G v).length = 1).image
      EncodedNode.privateOne
  have hnodes : (encodedCircuit G).nodes = entries ∪ routes ∪ privateConstants := rfl
  have he : entries.card ≤ Fintype.card V := by
    calc
      _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
      _ = Fintype.card V := Finset.card_univ
  have hr : routes.card ≤ G.edges.card := routeNodes_card_le_edges G
  have hp : privateConstants.card ≤ Fintype.card V := by
    calc
      _ ≤ ((Finset.univ : Finset V).filter fun v => (successors G v).length = 1).card :=
        Finset.card_image_le
      _ ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
      _ = Fintype.card V := Finset.card_univ
  rw [hnodes]
  have h1 := Finset.card_union_le entries routes
  have h2 := Finset.card_union_le (entries ∪ routes) privateConstants
  omega

theorem encodedCircuit_size_le (G : InputDAG V) :
    (encodedCircuit G).size ≤ 6 * (Fintype.card V + G.edges.card) := by
  have hn := encodedCircuit_node_card_le G
  have he := encodedCircuit_edge_card_le_twice_nodes G
  unfold EncodedCircuit.size
  omega

end EmptySupportDAG



namespace EmptySupportDAG

theorem transGen_projection_or_descent {U V : Type*}
    (edge : U → U → Prop) (original : V → V → Prop)
    (owner : U → V) (rank : U → ℕ)
    (hstep : ∀ a b, edge a b → original (owner a) (owner b) ∨
      (owner a = owner b ∧ rank b < rank a))
    {a b : U} (hpath : Relation.TransGen edge a b) :
    Relation.TransGen original (owner a) (owner b) ∨
      (owner a = owner b ∧ rank b < rank a) := by
  induction hpath with
  | single h =>
      rcases hstep _ _ h with h | h
      · exact Or.inl (Relation.TransGen.single h)
      · exact Or.inr h
  | tail hab hbc ih =>
      rcases ih with hprojected | ⟨heq, hdecrease⟩
      · rcases hstep _ _ hbc with hlast | ⟨hlastOwner, hlastRank⟩
        · exact Or.inl (Relation.TransGen.tail hprojected hlast)
        · left
          simpa only [← hlastOwner] using hprojected
      · rcases hstep _ _ hbc with hlast | ⟨hlastOwner, hlastRank⟩
        · left
          simpa only [heq] using Relation.TransGen.single hlast
        · exact Or.inr ⟨heq.trans hlastOwner, lt_trans hlastRank hdecrease⟩

theorem acyclic_of_projection_or_descent {U V : Type*}
    (edge : U → U → Prop) (original : V → V → Prop)
    (owner : U → V) (rank : U → ℕ)
    (hstep : ∀ a b, edge a b → original (owner a) (owner b) ∨
      (owner a = owner b ∧ rank b < rank a))
    (hacyclic : ∀ v, ¬ Relation.TransGen original v v) :
    ∀ a, ¬ Relation.TransGen edge a a := by
  intro a h
  rcases transGen_projection_or_descent edge original owner rank hstep h with hcycle | ⟨_, hlt⟩
  · exact hacyclic (owner a) hcycle
  · exact Nat.lt_irrefl _ hlt

theorem reflTransGen_projects {U V : Type*}
    (edge : U → U → Prop) (original : V → V → Prop) (owner : U → V)
    (hstep : ∀ a b, edge a b → original (owner a) (owner b) ∨ owner a = owner b)
    {a b : U} (hpath : Relation.ReflTransGen edge a b) :
    Relation.ReflTransGen original (owner a) (owner b) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
      rcases hstep _ _ hbc with hlast | heq
      · exact ih.tail hlast
      · simpa only [← heq] using ih

theorem reflTransGen_lifts {U V : Type*}
    (edge : U → U → Prop) (original : V → V → Prop) (entry : V → U)
    (hstep : ∀ a b, original a b → Relation.ReflTransGen edge (entry a) (entry b))
    {a b : V} (hpath : Relation.ReflTransGen original a b) :
    Relation.ReflTransGen edge (entry a) (entry b) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact ih.trans (hstep _ _ hbc)

end EmptySupportDAG



set_option autoImplicit false

namespace EmptySupportDAG

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The computed successor list enumerates exactly the input edges out of a vertex. -/
theorem mem_successors_iff_inputEdge (G : InputDAG V) (v u : V) :
    u ∈ successors G v ↔ inputEdge G v u := by
  simp [successors, inputEdge]

/-- An encoded edge is precisely a child occurrence of a node in the circuit. -/
theorem encodedEdge_iff_child (G : InputDAG V) (a b : EncodedNode V) :
    encodedEdge G a b ↔ a ∈ (encodedCircuit G).nodes ∧ b ∈ (encodedCircuit G).children a := by
  simp [encodedEdge, EncodedCircuit.edge, EncodedCircuit.edgeSet]

/-- Entry children of a binary expansion are drawn from its vertex list. -/
theorem entry_mem_binaryChildren (v u : V) (xs : List V)
    (h : EncodedNode.entry u ∈ binaryChildren v xs) : u ∈ xs := by
  cases xs with
  | nil => simp [binaryChildren] at h
  | cons x tail =>
    cases tail with
    | nil => simpa [binaryChildren] using h
    | cons y rest =>
      by_cases hr : rest = []
      · simp [binaryChildren, hr] at h
        simpa [hr] using h
      · simp [binaryChildren, hr] at h
        simp [h]

private theorem suffixes_self_local (xs : List V) : xs ∈ suffixes xs := by
  induction xs with
  | nil => simp [suffixes]
  | cons x xs ih => simp [suffixes]

private theorem suffixes_tail_mem_local (xs ys : List V) (h : ys ∈ suffixes xs) :
    ys.tail ∈ suffixes xs := by
  induction xs with
  | nil =>
      simp [suffixes] at h ⊢
      subst ys
      simp
  | cons x xs ih =>
      simp only [suffixes, List.mem_cons] at h ⊢
      rcases h with h | h
      · subst ys
        right
        exact suffixes_self_local xs
      · right
        exact ih h

private theorem entry_mem_encodedNodeSet (G : InputDAG V) (v : V) :
    EncodedNode.entry v ∈ encodedNodeSet G := by
  simp [encodedNodeSet]

private theorem route_mem_encodedNodeSet (G : InputDAG V) (v : V) (s : List V)
    (hs : s ∈ suffixes ((successors G v).drop 1)) (hlen : 2 ≤ s.length) :
    EncodedNode.route v s ∈ encodedNodeSet G := by
  have hs' : s ∈ suffixes (successors G v).tail := by
    simpa [List.drop] using hs
  simp [encodedNodeSet, hs', hlen]

private theorem encodedEdge_of_node_child (G : InputDAG V)
    (a b : EncodedNode V) (ha : a ∈ (encodedCircuit G).nodes)
    (hb : b ∈ (encodedCircuit G).children a) : encodedEdge G a b := by
  rw [encodedEdge_iff_child]
  exact ⟨ha, hb⟩

/-- From any route node, the encoding reaches every vertex in its suffix. -/
theorem route_reaches_suffix_member (G : InputDAG V) (v : V) (xs : List V)
    (hs : xs ∈ suffixes ((successors G v).drop 1)) (hlen : 2 ≤ xs.length)
    (u : V) (hu : u ∈ xs) :
    Relation.ReflTransGen (encodedEdge G) (.route v xs) (.entry u) := by
  induction xs with
  | nil => simp at hlen
  | cons a tail ih =>
    cases tail with
    | nil => simp at hlen
    | cons b rest =>
      by_cases hrest : rest = []
      · subst rest
        have hsource : EncodedNode.route v [a, b] ∈ (encodedCircuit G).nodes := by
          simpa [encodedCircuit] using route_mem_encodedNodeSet G v [a, b] hs (by simp)
        have hedgeA : encodedEdge G (.route v [a, b]) (.entry a) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren]
        have hedgeB : encodedEdge G (.route v [a, b]) (.entry b) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren]
        simp at hu
        rcases hu with rfl | rfl
        · exact Relation.ReflTransGen.single hedgeA
        · exact Relation.ReflTransGen.single hedgeB
      · have htail : (b :: rest) ∈ suffixes ((successors G v).drop 1) := by
          have := suffixes_tail_mem_local ((successors G v).drop 1) (a :: b :: rest) hs
          simpa using this
        have htail_len : 2 ≤ (b :: rest).length := by
          simp only [List.length_cons]
          have hpos : 0 < rest.length := List.length_pos_iff.mpr hrest
          omega
        have hsource : EncodedNode.route v (a :: b :: rest) ∈
            (encodedCircuit G).nodes := by
          simpa [encodedCircuit] using route_mem_encodedNodeSet G v (a :: b :: rest) hs hlen
        have hedgeA : encodedEdge G (.route v (a :: b :: rest)) (.entry a) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren, hrest]
        have hedgeRoute : encodedEdge G (.route v (a :: b :: rest))
            (.route v (b :: rest)) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren, hrest]
        simp only [List.mem_cons] at hu
        rcases hu with hua | hub
        · subst u
          exact Relation.ReflTransGen.single hedgeA
        · have hub' : u ∈ b :: rest := by simpa [List.mem_cons] using hub
          exact (Relation.ReflTransGen.single hedgeRoute).trans
            (ih htail htail_len hub')

theorem inputEdge_expands_to_encodedPath (G : InputDAG V) (v u : V)
    (h : inputEdge G v u) :
    Relation.ReflTransGen (encodedEdge G) (.entry v) (.entry u) := by
  have hu : u ∈ successors G v := (mem_successors_iff_inputEdge G v u).mpr h
  cases hxs : successors G v with
  | nil => simp [hxs] at hu
  | cons a tail =>
    cases tail with
    | nil =>
      have hu' : u = a := by simpa [hxs] using hu
      subst u
      have hsource : EncodedNode.entry v ∈ (encodedCircuit G).nodes := by
        simp [encodedCircuit, encodedNodeSet]
      have hedge : encodedEdge G (.entry v) (.entry a) := by
        apply encodedEdge_of_node_child G _ _ hsource
        simpa [encodedCircuit, hxs, binaryChildren]
      exact Relation.ReflTransGen.single hedge
    | cons b rest =>
      by_cases hrest : rest = []
      · subst rest
        simp [hxs] at hu
        have hsource : EncodedNode.entry v ∈ (encodedCircuit G).nodes := by
          simp [encodedCircuit, encodedNodeSet]
        have hedgeA : encodedEdge G (.entry v) (.entry a) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren, hxs]
        have hedgeB : encodedEdge G (.entry v) (.entry b) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren, hxs]
        rcases hu with hua | hub
        · subst u
          exact Relation.ReflTransGen.single hedgeA
        · subst u
          exact Relation.ReflTransGen.single hedgeB
      · simp only [hxs, List.mem_cons] at hu
        have hsource : EncodedNode.entry v ∈ (encodedCircuit G).nodes := by
          simp [encodedCircuit, encodedNodeSet]
        have htail : (b :: rest) ∈ suffixes ((successors G v).drop 1) := by
          rw [hxs]
          simp [suffixes]
        have htail_len : 2 ≤ (b :: rest).length := by
          simp only [List.length_cons]
          have : 0 < rest.length := List.length_pos_iff.mpr hrest
          omega
        have hedgeRoute : encodedEdge G (.entry v) (.route v (b :: rest)) := by
          apply encodedEdge_of_node_child G _ _ hsource
          simp [encodedCircuit, binaryChildren, hxs, hrest]
        rcases hu with hua | hub
        · subst u
          have hedgeA : encodedEdge G (.entry v) (.entry a) := by
            apply encodedEdge_of_node_child G _ _ hsource
            simp [encodedCircuit, binaryChildren, hxs, hrest]
          exact Relation.ReflTransGen.single hedgeA
        · have hub' : u ∈ b :: rest := by simpa [List.mem_cons] using hub
          exact (Relation.ReflTransGen.single hedgeRoute).trans
            (route_reaches_suffix_member G v (b :: rest) htail htail_len u hub')

theorem inputEdge_encodedPath_exists (G : InputDAG V) (v u : V)
    (h : inputEdge G v u) :
    Relation.ReflTransGen (encodedEdge G) (.entry v) (.entry u) :=
  inputEdge_expands_to_encodedPath G v u h

/-- The single-edge construction extends to every input reachability path. -/
theorem inputReachability_encodedPath_exists (G : InputDAG V) (s t : V)
    (h : Relation.ReflTransGen (inputEdge G) s t) :
    Relation.ReflTransGen (encodedEdge G) (.entry s) (.entry t) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hedge ih =>
    exact ih.trans (inputEdge_expands_to_encodedPath G _ _ hedge)
end EmptySupportDAG



set_option autoImplicit false

namespace EmptySupportDAG

variable {V : Type*} [Fintype V] [DecidableEq V]

def owner : EncodedNode V → V
  | .entry v => v
  | .route v _ => v
  | .privateOne v => v

noncomputable def rank (G : InputDAG V) : EncodedNode V → ℕ
  | .entry v => (successors G v).length + 1
  | .route _ s => s.length
  | .privateOne _ => 0

private theorem successor_mem_inputEdge (G : InputDAG V) {v w : V}
    (h : w ∈ successors G v) : inputEdge G v w := by
  simp only [successors, List.mem_map] at h
  rcases h with ⟨e, he, rfl⟩
  have hfilter : e ∈ G.edges.filter (fun e => e.1 = v) := by
    simpa using he
  rcases Finset.mem_filter.mp hfilter with ⟨hedge, hsrc⟩
  change (v, e.2) ∈ G.edges
  rw [← hsrc]
  exact hedge


theorem suffix_member_of_base (xs s : List V) (hs : s ∈ suffixes xs) :
    ∀ a ∈ s, a ∈ xs := by
  induction xs generalizing s with
  | nil =>
      simp [suffixes] at hs
      subst s
      simp
  | cons x xs ih =>
      simp only [suffixes, List.mem_cons] at hs
      rcases hs with hs | hs
      · subst s
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact List.Mem.head _
        · exact List.Mem.tail x ha
      · intro a ha
        exact List.Mem.tail x (ih s hs a ha)

theorem mem_of_mem_drop_one {xs : List V} {a : V}
    (h : a ∈ xs.drop 1) : a ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x xs => exact List.Mem.tail x h

theorem route_child_owner_rank (G : InputDAG V) (v : V) (s : List V)
    (b : EncodedNode V)
    (hnode : EncodedNode.route v s ∈ encodedNodeSet G)
    (hchild : b ∈ binaryChildren v s) :
    inputEdge G v (owner b) ∨
      (owner b = v ∧ rank G b < rank G (.route v s)) := by
  rcases route_node_data G v s hnode with ⟨hs, hlen⟩
  cases s with
  | nil => simp at hlen
  | cons x tail =>
    cases tail with
    | nil => simp at hlen
    | cons y rest =>
      by_cases hrest : rest = []
      · subst rest
        simp [binaryChildren] at hchild
        rcases hchild with hchild | hchild
        · cases hchild
          left
          apply successor_mem_inputEdge
          exact mem_of_mem_drop_one
            (suffix_member_of_base _ _ hs x (by simp))
        · cases hchild
          left
          apply successor_mem_inputEdge
          exact mem_of_mem_drop_one
            (suffix_member_of_base _ _ hs y (by simp))
      · simp [binaryChildren, hrest] at hchild
        rcases hchild with hchild | hchild
        · cases hchild
          left
          apply successor_mem_inputEdge
          exact mem_of_mem_drop_one
            (suffix_member_of_base _ _ hs x (by simp))
        · cases hchild
          right
          constructor
          · rfl
          · simp [rank]

end EmptySupportDAG



namespace EmptySupportDAG

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem entry_child_owner_rank (G : InputDAG V) (v : V) (b : EncodedNode V)
    (hchild : b ∈ binaryChildren v (successors G v)) :
    inputEdge G (owner (.entry v)) (owner b) ∨
      (owner (.entry v) = owner b ∧ rank G b < rank G (.entry v)) := by
  cases hs : successors G v with
  | nil => simp [hs, binaryChildren] at hchild
  | cons x tail =>
      cases tail with
      | nil =>
          simp [hs, binaryChildren] at hchild
          rcases hchild with hchild | hchild
          · cases hchild
            left
            exact (mem_successors_iff_inputEdge G v x).mp (by simp [hs])
          · cases hchild
            right
            simp [owner, rank, hs]
      | cons y rest =>
          cases rest with
          | nil =>
              simp [hs, binaryChildren] at hchild
              rcases hchild with hchild | hchild
              · cases hchild
                left
                exact (mem_successors_iff_inputEdge G v x).mp (by simp [hs])
              · cases hchild
                left
                exact (mem_successors_iff_inputEdge G v y).mp (by simp [hs])
          | cons z rest =>
              simp [hs, binaryChildren] at hchild
              rcases hchild with hchild | hchild
              · cases hchild
                left
                exact (mem_successors_iff_inputEdge G v x).mp (by simp [hs])
              · cases hchild
                right
                constructor
                · rfl
                · simp [owner, rank, hs]

end EmptySupportDAG



namespace EmptySupportDAG

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem encodedEdge_owner_rank (G : InputDAG V) (a b : EncodedNode V)
    (h : encodedEdge G a b) :
    inputEdge G (owner a) (owner b) ∨
      (owner a = owner b ∧ rank G b < rank G a) := by
  have hp := (encodedEdge_iff_child G a b).mp h
  cases a with
  | entry v =>
      apply entry_child_owner_rank G v b
      simpa [encodedCircuit] using hp.2
  | route v s =>
      have hn : EncodedNode.route v s ∈ encodedNodeSet G := by
        simpa [encodedCircuit] using hp.1
      have hc : b ∈ binaryChildren v s := by simpa [encodedCircuit] using hp.2
      rcases route_child_owner_rank G v s b hn hc with hEdge | ⟨howner, hrank⟩
      · left
        simpa [owner] using hEdge
      · right
        exact ⟨howner.symm, hrank⟩
  | privateOne v => simp [encodedCircuit] at hp

theorem complete_reachability_target : EmptySupportReachabilityTarget (V := V) := by
  intro G s t
  have hstep := encodedEdge_owner_rank G
  have hacyclic : (encodedCircuit G).isAcyclic := by
    change ∀ a, ¬ Relation.TransGen (encodedEdge G) a a
    exact acyclic_of_projection_or_descent (encodedEdge G) (inputEdge G) owner
      (rank G) hstep G.acyclic
  refine ⟨encodedCircuit_wellFormed G, hacyclic, encodedCircuit_size_le G, ?_⟩
  constructor
  · exact inputReachability_encodedPath_exists G s t
  · intro h
    have hproject := reflTransGen_projects (encodedEdge G) (inputEdge G) owner
      (fun a b hab => by
        rcases hstep a b hab with hinput | ⟨howner, _⟩
        · exact Or.inl hinput
        · exact Or.inr howner) h
    simpa [owner] using hproject

end EmptySupportDAG


theorem solution {V : Type*} [Fintype V] [DecidableEq V] :
    EmptySupportDAG.EmptySupportReachabilityTarget (V := V) :=
  EmptySupportDAG.complete_reachability_target

#print axioms solution
