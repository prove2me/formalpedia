-- Prove2me | solution 1 for ARTreeCover.Supplement.theorem_26
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:39:11.817485+00:00
-- url     : https://prove2.me/submissions/d9e5e16e-9a9c-4515-a3de-1c250d9acb9a

import Definitions.hex_64.hex_16.Def_ARTreeCover_IsPairwiseCover
import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_e6.hex_8b.Def_ARTreeCover_Supplement_HasPathSep
import Definitions.hex_93.hex_2a.Def_ARTreeCover_Supplement_IsVertexSeparable
import Definitions.hex_c6.hex_2d.Def_ARTreeCover_Supplement_IsAlmostRamseyTree

open scoped ENNReal
open ARTreeCover ARTreeCover.Supplement

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem route_le {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : G.distIn U a b ≤ r := by
  obtain ⟨p, hp, hw⟩ := h
  exact iInf_le_of_le p (iInf_le_of_le hp hw)

private theorem route_add {U : Set V} {a b c : V} {r s : ℝ≥0∞}
    (h : Route G U a b r) (h' : Route G U b c s) : Route G U a c (r + s) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hw'⟩ := h'
  refine ⟨p.append q, fun x hx => (p.mem_support_append_iff q |>.mp hx).elim (hp x) (hq x), ?_⟩
  simpa only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
    using add_le_add hw hw'

private theorem route_rev {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : Route G U a b r) : Route G U b a r := by
  obtain ⟨p, hp, hw⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · simpa using hp
  · simpa [WGraph.walkWeight] using hw

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

private theorem route_ball [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.dist a b ≤ r) (hr : r ≠ ∞) (hu : ∀ x, G.dist a x ≤ r → x ∈ U) :
    Route G U a b r := by
  classical
  have hall : G.distIn Set.univ a b ≤ r := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall hr
  refine ⟨p, ?_, hw⟩
  intro x hx
  apply hu
  refine iInf_le_of_le (p.takeUntil x hx) (le_trans ?_ hw)
  have he := congrArg G.walkWeight (p.take_spec hx)
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  exact (le_add_right le_rfl).trans_eq he

end Routes

private theorem complete_parts {V : Type} [DecidableEq V] [Fintype V] (P : Set (Finset V))
    (hne : ∀ B ∈ P, B.Nonempty)
    (huniq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B) :
    ∃ Q : Finpartition (Finset.univ : Finset V), (∀ B ∈ P, B ∈ Q.parts) ∧
      ∀ B ∈ Q.parts, B ∈ P ∨ ∃ x, B = {x} := by
  classical
  let Q := Finset.univ.filter fun B : Finset V => B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A
  have mem : ∀ B, B ∈ Q ↔ B ∈ P ∨ ∃ x, B = {x} ∧ ∀ A ∈ P, x ∉ A := by simp [Q]
  have hn : ∅ ∉ Q := by
    intro h
    rcases (mem _).mp h with he | ⟨x, he, _⟩
    · exact (hne _ he).ne_empty rfl
    · simp at he
  have hex : ∀ x ∈ (Finset.univ : Finset V), ∃! B, B ∈ Q ∧ x ∈ B := by
    intro x _
    by_cases h : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, ha, hx⟩ := h
      refine ⟨A, ⟨(mem _).mpr (Or.inl ha), hx⟩, ?_⟩
      rintro B ⟨hb, hx'⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, hy⟩
      · exact huniq B hb' A ha _ hx' hx
      obtain rfl := Finset.mem_singleton.mp hx'
      exact (hy A ha hx).elim
    · push Not at h
      refine ⟨{x}, ⟨(mem _).mpr (Or.inr ⟨x, rfl, h⟩), by simp⟩, ?_⟩
      rintro B ⟨hb, hx⟩
      rcases (mem _).mp hb with hb' | ⟨y, rfl, _⟩
      · exact (h B hb' hx).elim
      rw [Finset.mem_singleton.mp hx]
  refine ⟨Finpartition.ofExistsUnique Q (fun _ _ => Finset.subset_univ _) hex hn,
    fun B hb => (mem B).mpr (Or.inl hb), ?_⟩
  intro B hb
  exact ((mem B).mp hb).imp_right fun ⟨x, he, _⟩ => ⟨x, he⟩

private theorem singleton_radius {V : Type} (G : WGraph V) (x : V) (r : ℝ) :
    RadiusLE G true {x} r := by
  refine ⟨x, by simp, ?_⟩
  intro y hy
  obtain rfl := Finset.mem_singleton.mp hy
  exact route_le G ⟨SimpleGraph.Walk.nil, by simp, by simp [WGraph.walkWeight]⟩

section Footprints
variable {V : Type} (G : WGraph V)

private theorem route_sub {A B : Set V} (h : A ⊆ B) {x y : V} {r s : ℝ≥0∞} (hle : r ≤ s)
    (hx : Route G A x y r) : Route G B x y s := by
  obtain ⟨p, hp, hw⟩ := hx
  exact ⟨p, fun z hz => h (hp z hz), hw.trans hle⟩

private theorem footprint [Fintype V] [DecidableEq V] (x y : V) {Δ : ℝ}
    (h : G.dist x y ≤ ENNReal.ofReal Δ) :
    ∃ A : Finset V, x ∈ A ∧ y ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A,
      Route G (↑A) a b (ENNReal.ofReal Δ) := by
  have hall : G.distIn Set.univ x y ≤ ENNReal.ofReal Δ := by
    simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hw⟩ := route_min G hall ENNReal.ofReal_ne_top
  refine ⟨p.support.toFinset, List.mem_toFinset.mpr p.start_mem_support,
    List.mem_toFinset.mpr p.end_mem_support, ?_⟩
  intro a ha b hb
  have aux : ∀ {u v : V} (w : G.graph.Walk u v), w.support ⊆ p.support →
      G.walkWeight w ≤ G.walkWeight p → ∀ z ∈ w.support,
      Route G (↑p.support.toFinset) u z (ENNReal.ofReal Δ) := by
    intro u v w hs hp z hz
    refine ⟨w.takeUntil z hz, fun t ht => List.mem_toFinset.mpr (hs (w.support_takeUntil_subset_support hz ht)), ?_⟩
    have he := congrArg G.walkWeight (w.take_spec hz)
    simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
    exact ((le_add_right le_rfl).trans_eq he).trans (hp.trans hw)
  have ha' := List.mem_toFinset.mp ha
  have hb' := List.mem_toFinset.mp hb
  have he := congrArg G.walkWeight (p.take_spec ha')
  simp only [WGraph.walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append] at he
  have hm : b ∈ ((p.takeUntil a ha').append (p.dropUntil a ha')).support := by
    rw [p.take_spec ha']
    exact hb'
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · apply aux (p.takeUntil a ha').reverse _ _ b (by simpa using hl)
    · intro t ht
      exact p.support_takeUntil_subset_support ha' (by simpa using ht)
    · simpa [WGraph.walkWeight] using (le_add_right le_rfl).trans_eq he
  · apply aux (p.dropUntil a ha') _ _ b hr
    · exact p.support_dropUntil_subset_support ha'
    · exact (le_add_left le_rfl).trans_eq he

end Footprints

section Intrinsic
open SimpleGraph
variable {V : Type} (G : WGraph V)

private theorem weight_fin {x y : V} (p : G.graph.Walk x y) : G.walkWeight p ≠ ∞ := by
  induction p with
  | nil => simp [WGraph.walkWeight]
  | cons _ _ ih => simpa [WGraph.walkWeight, ENNReal.add_eq_top] using ih

private theorem intrinsic_tri (U : Set V) (x y z : V) :
    G.distIn U x z ≤ G.distIn U x y + G.distIn U y z := by
  unfold WGraph.distIn
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hp => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  rw [ENNReal.add_iInf]
  exact le_iInf fun hq => route_le G (route_add G ⟨p, hp, le_rfl⟩ ⟨q, hq, le_rfl⟩)

private theorem intrinsic_symm (U : Set V) (x y : V) : G.distIn U x y = G.distIn U y x := by
  have aux : ∀ a b, G.distIn U a b ≤ G.distIn U b a := fun a b =>
    le_iInf fun p => le_iInf fun hp => route_le G (route_rev G ⟨p, hp, le_rfl⟩)
  exact le_antisymm (aux x y) (aux y x)

private theorem intrinsic_self {U : Set V} {x : V} (hx : x ∈ U) : G.distIn U x x = 0 := by
  exact le_antisymm (route_le G ⟨Walk.nil, by simpa using hx, by simp [WGraph.walkWeight]⟩) bot_le

private theorem initial_shortest {U : Set V} {x y z : V} (p : G.graph.Walk x y)
    (q : G.graph.Walk y z) (h : ∀ a ∈ (p.append q).support, a ∈ U)
    (he : G.walkWeight (p.append q) = G.distIn U x z) :
    G.walkWeight p = G.distIn U x y ∧ G.walkWeight q = G.distIn U y z := by
  have hp : G.distIn U x y ≤ G.walkWeight p :=
    route_le G ⟨p, fun _ hx => h _ ((p.mem_support_append_iff q).mpr (.inl hx)), le_rfl⟩
  have hq : G.distIn U y z ≤ G.walkWeight q :=
    route_le G ⟨q, fun _ hx => h _ ((p.mem_support_append_iff q).mpr (.inr hx)), le_rfl⟩
  have heq : G.walkWeight p + G.walkWeight q ≤ G.distIn U x y + G.distIn U y z := by
    simpa [WGraph.walkWeight] using he.trans_le (intrinsic_tri G U x y z)
  exact ⟨le_antisymm ((ENNReal.add_le_add_iff_right (weight_fin G q)).mp
    (heq.trans (add_le_add le_rfl hq))) hp, le_antisymm
    ((ENNReal.add_le_add_iff_left (weight_fin G p)).mp (heq.trans (add_le_add hp le_rfl))) hq⟩

private theorem path_coordinates {U : Set V} {x y : V} (p : G.graph.Walk x y)
    (h : ∀ a ∈ p.support, a ∈ U) (he : G.walkWeight p = G.distIn U x y) :
    ∃ f : V → ℝ, (∀ z, f z = (G.distIn U x z).toReal) ∧ ∀ u ∈ p.support, ∀ v ∈ p.support,
      G.distIn U u v = ENNReal.ofReal |f u - f v| := by
  classical
  let f := fun a => (G.distIn U x a).toReal
  have pair : ∀ {u v} (a : G.graph.Walk x u) (b : G.graph.Walk u v) (c : G.graph.Walk v y),
      (a.append b).append c = p → G.distIn U u v = ENNReal.ofReal |f u - f v| := by
    intro u v a b c hh
    have h₁ := (initial_shortest G (a.append b) c (by rw [hh]; exact h) (by rw [hh]; exact he)).1
    have h₂ := initial_shortest G a b (fun z hz => h z (hh ▸
      ((a.append b).mem_support_append_iff c).mpr (.inl hz))) h₁
    have h₃ : G.walkWeight (a.append b) = G.walkWeight a + G.walkWeight b := by
      simp [WGraph.walkWeight]
    unfold f
    rw [← h₂.1, ← h₂.2, ← h₁, h₃, ENNReal.toReal_add (weight_fin G a) (weight_fin G b),
      sub_add_cancel_left, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (weight_fin G b)]
  refine ⟨f, fun _ => rfl, ?_⟩
  intro u hu v hv
  have hm : v ∈ ((p.takeUntil u hu).append (p.dropUntil u hu)).support := by rw [p.take_spec hu]; exact hv
  rcases (Walk.mem_support_append_iff _ _).mp hm with hl | hr
  · rw [intrinsic_symm, abs_sub_comm]
    exact pair ((p.takeUntil u hu).takeUntil v hl) ((p.takeUntil u hu).dropUntil v hl)
      (p.dropUntil u hu) (by rw [Walk.take_spec, Walk.take_spec])
  · exact pair (p.takeUntil u hu) ((p.dropUntil u hu).takeUntil v hr) ((p.dropUntil u hu).dropUntil v hr)
      (by rw [← Walk.append_assoc, Walk.take_spec, Walk.take_spec])

variable [Fintype V]

private noncomputable def disk (U : Set V) (r : ℝ) (c : V) : Finset V := by
  classical
  exact Finset.univ.filter fun z => G.distIn U c z ≤ ENNReal.ofReal r

private theorem disk_mem (U : Set V) (r : ℝ) (c z : V) :
    z ∈ disk G U r c ↔ G.distIn U c z ≤ ENNReal.ofReal r := by
  classical
  simp [disk]

private theorem disk_sub (U : Set V) (r : ℝ) (c : V) : (↑(disk G U r c) : Set V) ⊆ U := by
  intro x hx
  obtain ⟨p, hp, _⟩ := route_min G ((disk_mem G U r c x).mp hx) ENNReal.ofReal_ne_top
  exact hp x p.end_mem_support

private theorem disk_route {U : Set V} {r : ℝ} {c x : V} (hx : x ∈ disk G U r c) :
    Route G (↑(disk G U r c)) c x (ENNReal.ofReal r) := by
  classical
  obtain ⟨p, hp, hw⟩ := route_min G ((disk_mem G U r c x).mp hx) ENNReal.ofReal_ne_top
  refine ⟨p, ?_, hw⟩
  intro y hy
  apply (disk_mem G U r c y).mpr
  have h := congrArg G.walkWeight (p.take_spec hy)
  simp only [WGraph.walkWeight, Walk.edges_append, List.map_append, List.sum_append] at h
  exact route_le G ⟨p.takeUntil y hy, fun z hz => hp z (p.support_takeUntil_subset_support hy hz),
    ((le_add_right le_rfl).trans_eq h).trans hw⟩

private theorem disk_radius {U : Set V} (r : ℝ) {c : V} (hc : c ∈ U) :
    RadiusLE G true (disk G U r c) r :=
  ⟨c, (disk_mem G U r c c).mpr (by rw [intrinsic_self G hc]; exact bot_le),
    fun _ h => route_le G (disk_route G h)⟩

end Intrinsic

section Clusters
variable {V : Type} [Fintype V] (G : WGraph V)

private def Batch (U : Set V) (r : ℝ) (P : Set (Finset V)) :=
  (∀ C ∈ P, (↑C : Set V) ⊆ U ∧ RadiusLE G true C r) ∧
  ∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C

private def Tight (Δ : ℝ) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, Route G (↑A) x y (ENNReal.ofReal Δ)

private def Captures {I : Type} (F : I → Set (Finset V)) (A : Finset V) :=
  ∃ i, ∃ B ∈ F i, A ⊆ B

private theorem batch_empty (U : Set V) (r : ℝ) : Batch G U r ∅ := by simp [Batch]

private theorem batch_pad {I : Type} (U : Set V) (r : ℝ) (F : I → Set (Finset V))
    (hF : ∀ i, Batch G U r (F i)) {j : ℕ} (e : I ↪ Fin j) :
    ∃ H : Fin j → Set (Finset V), (∀ i, Batch G U r (H i)) ∧
      ∀ A, Captures F A → Captures H A := by
  let H := fun i => {B | ∃ a, e a = i ∧ B ∈ F a}
  refine ⟨H, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rintro B ⟨a, _, h⟩
      exact (hF a).1 B h
    rintro B ⟨a, ha, h⟩ C ⟨b, hb, h'⟩ x hx hx'
    obtain rfl := e.injective (ha.trans hb.symm)
    exact (hF a).2 B h C h' x hx hx'
  · rintro A ⟨a, B, hb, hs⟩
    exact ⟨e a, B, ⟨a, rfl, hb⟩, hs⟩

private theorem near_centers {U Q : Set V} {ρ : Option V} (h : IsShortestPathSet G U Q ρ)
    (w : ℝ) (hw : 0 < w) :
    ∃ (f : V → ℝ) (z : ℤ → V),
      (∀ x ∈ Q, ∀ y ∈ Q, G.distIn U x y = ENNReal.ofReal |f x - f y|) ∧
      (∀ a, ρ = some a → ∀ x ∈ Q, f x = (G.distIn U a x).toReal ∧ G.distIn U a x ≠ ∞) ∧
      Q ⊆ U ∧ ∀ x ∈ Q, z ⌊f x / w⌋ ∈ Q ∧
        ⌊f (z ⌊f x / w⌋) / w⌋ = ⌊f x / w⌋ ∧ G.distIn U (z ⌊f x / w⌋) x ≤ ENNReal.ofReal w := by
  classical
  obtain ⟨a,b,p,_,hs,he,rfl,hroot⟩ := h
  obtain ⟨f,hpos,hf⟩ := path_coordinates G p hs he
  let _ : Nonempty V := ⟨a⟩
  have hex : ∀ j : ℤ, (∃ x ∈ p.support, ⌊f x / w⌋ = j) → ∃ x ∈ p.support, ⌊f x / w⌋ = j := fun _ h => h
  choose! z hz heq using hex
  refine ⟨f,z,hf,?_,fun x hx => hs x hx, ?_⟩
  · intro u hu x hx
    have ha : u = a := by rw [hu] at hroot; simpa using hroot
    subst u
    exact ⟨hpos x,by rw [hf a p.start_mem_support x hx]; exact ENNReal.ofReal_ne_top⟩
  intro x hx
  let j := ⌊f x / w⌋
  have h₀ : ∃ y ∈ p.support, ⌊f y / w⌋ = j := ⟨x, hx, rfl⟩
  refine ⟨hz j h₀, heq j h₀, ?_⟩
  rw [hf _ (hz j h₀) _ hx]
  apply ENNReal.ofReal_le_ofReal
  have lo : ∀ y, ⌊f y / w⌋ = j → (j : ℝ) * w ≤ f y := by
    intro y hy
    exact (le_div_iff₀ hw).mp (by rw [← hy]; exact Int.floor_le _)
  have hi : ∀ y, ⌊f y / w⌋ = j → f y < ((j : ℝ) + 1) * w := by
    intro y hy
    exact (div_lt_iff₀ hw).mp (by rw [← hy]; exact Int.lt_floor_add_one _)
  have h₁ := lo x rfl
  have h₂ := hi x rfl
  have h₃ := lo _ (heq j h₀)
  have h₄ := hi _ (heq j h₀)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem bin_unique {a b w R : ℝ} (hw : 0 < w) {m : ℕ} (hwide : 2 * R ≤ ((m : ℝ) - 1) * w)
    (he : ⌊a / w⌋ ≡ ⌊b / w⌋ [ZMOD (m : ℤ)]) (h : |a - b| ≤ 2 * R) : ⌊a / w⌋ = ⌊b / w⌋ := by
  have aux : ∀ a b : ℝ, ⌊a / w⌋ ≡ ⌊b / w⌋ [ZMOD (m : ℤ)] → b - a ≤ 2 * R → ⌊b / w⌋ ≤ ⌊a / w⌋ := by
    intro x y he hxy
    by_contra! hlt
    have hmod := Int.le_of_dvd (sub_pos.mpr hlt) he.dvd
    have hgap : (m : ℝ) ≤ (⌊y / w⌋ : ℝ) - ⌊x / w⌋ := by exact_mod_cast hmod
    have lo := (le_div_iff₀ hw).mp (Int.floor_le (y / w))
    have hi := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x / w))
    linarith only [hxy, lo, hi, hwide, mul_le_mul_of_nonneg_right hgap hw.le]
  exact le_antisymm (aux b a he.symm (abs_le.mp h).2) (aux a b he (by linarith [(abs_le.mp h).1]))

end Clusters

section Region
open SimpleGraph
variable {V : Type} [Fintype V] (G : WGraph V)

private def region (U : Set V) : WGraph V where
  graph := {
    Adj x y := G.graph.Adj x y ∧ x ∈ U ∧ y ∈ U
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  w := G.w
  w_pos := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      exact G.w_pos _ (G.graph.mem_edgeSet.mpr he.1)

private theorem region_sub (U : Set V) : IsSubgraph G U (region G U) :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2, fun _ _ => rfl⟩

private theorem region_edges {U : Set V} {x y : V} (p : G.graph.Walk x y)
    (h : ∀ z ∈ p.support, z ∈ U) : ∀ e ∈ p.edges, e ∈ (region G U).graph.edgeSet := by
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    exact ⟨p.edges_subset_edgeSet he, h _ (p.fst_mem_support_of_mem_edges he),
      h _ (p.snd_mem_support_of_mem_edges he)⟩

private theorem region_tight {U : Set V} {A : Finset V} {Δ : ℝ}
    (hA : (↑A : Set V) ⊆ U) (ht : Tight G Δ A) : Tight (region G U) Δ A := by
  intro x hx y hy
  obtain ⟨p, hp, hw⟩ := ht _ hx _ hy
  have he := region_edges G p (fun z hz => hA (hp z hz))
  refine ⟨p.transfer _ he, by rwa [Walk.support_transfer], ?_⟩
  rw [WGraph.walkWeight, Walk.edges_transfer]
  exact hw

private theorem region_batch {U : Set V} {P : Set (Finset V)} {r : ℝ}
    (h : Batch (region G U) U r P) : Batch G U r P := by
  refine ⟨?_, h.2⟩
  intro B hb
  obtain ⟨hs,c,hc,hr⟩ := h.1 B hb
  refine ⟨hs,c,hc,?_⟩
  intro x hx
  obtain ⟨p,hp,hw⟩ := route_min _ (hr _ hx) ENNReal.ofReal_ne_top
  refine route_le G ⟨p.mapLe (region_sub G U).1, ?_, ?_⟩
  · rwa [Walk.support_mapLe_eq_support]
  · rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges]
    exact hw

private def component (U : Set V) (x : V) : Set V :=
  {y | ∃ p : G.graph.Walk x y, ∀ z ∈ p.support, z ∈ U}

private theorem comp_sub (U : Set V) (x : V) : component G U x ⊆ U := by
  rintro y ⟨p,hp⟩
  exact hp _ p.end_mem_support

private theorem comp_eq {U : Set V} {x y a : V} (hx : a ∈ component G U x) (hy : a ∈ component G U y) :
    component G U x = component G U y := by
  have aux : ∀ x y, a ∈ component G U x → a ∈ component G U y → component G U x ⊆ component G U y := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩ z ⟨r,hr⟩
    refine ⟨q.append (p.reverse.append r), ?_⟩
    intro b hb
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hb
    exact hb.elim (hq b) (fun h => h.elim (hp b) (hr b))
  exact Set.Subset.antisymm (aux _ _ hx hy) (aux _ _ hy hx)

private theorem balanced_back {U S : Set V} (h : IsBalancedSep (region G U).graph U S) :
    IsBalancedSep G.graph U S := by
  refine ⟨h.1, ?_⟩
  intro x hx
  refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_)) (h.2 _ hx)
  rintro y ⟨p,hp⟩
  exact ⟨p.transfer _ (region_edges G p (fun z hz => (hp z hz).1)), by rwa [Walk.support_transfer]⟩

end Region

private def LocalCut {V : Type} [Fintype V] (G : WGraph V) (Δ r : ℝ) (m : ℕ) :=
  ∀ U : Set V, ∃ S, IsBalancedSep G.graph U S ∧ ∃ P : Fin m → Set (Finset V),
    (∀ i, Batch G U r (P i)) ∧
    ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ x ∈ A, x ∈ S) → Captures P A

private theorem descend {V : Type} [Fintype V] {G : WGraph V} {Δ r : ℝ} {m : ℕ}
    (h : LocalCut G Δ r m) (j : ℕ) (U : Set V) (hu : U.ncard < 2 ^ (j + 1)) :
    ∃ P : Fin j × Fin m → Set (Finset V), (∀ i, Batch G U r (P i)) ∧
      ∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → 2 ≤ A.card → Captures P A := by
  classical
  induction j generalizing U with
  | zero =>
    refine ⟨fun _ => ∅, fun _ => batch_empty G _ _, ?_⟩
    intro A hA _ ha
    have hx := Set.ncard_le_ncard hA
    rw [Set.ncard_coe_finset] at hx
    change U.ncard < 2 at hu
    omega
  | succ j ih =>
    obtain ⟨S,hs,P,hp,hcov⟩ := h U
    let C := {B | ∃ x ∈ U \ S, B = component G (U \ S) x}
    have hC : ∀ B : ↥C, B.val ⊆ U ∧ B.val.ncard < 2 ^ (j + 1) := by
      rintro ⟨B, x, hx, rfl⟩
      refine ⟨fun _ h => (comp_sub G _ x h).1, ?_⟩
      have hsmall : 2 * (component G (U \ S) x).ncard ≤ U.ncard := hs.2 x hx
      rw [pow_succ] at hu
      change (component G (U \ S) x).ncard < _
      omega
    choose F hF hcover using fun B : ↥C => ih B.val (hC B).2
    let R := fun i => {D | ∃ B : ↥C, D ∈ F B i}
    have hR : ∀ i, Batch G U r (R i) := by
      intro i
      refine ⟨?_, ?_⟩
      · rintro D ⟨B,hb⟩
        exact ⟨((hF B i).1 _ hb).1.trans (hC B).1, ((hF B i).1 _ hb).2⟩
      rintro D ⟨B,hb⟩ E ⟨B',hb'⟩ x hx hx'
      have h₁ : x ∈ B.val := ((hF B i).1 _ hb).1 hx
      have h₂ : x ∈ B'.val := ((hF B' i).1 _ hb').1 hx'
      have he : B = B' := by
        apply Subtype.ext
        obtain ⟨a,_,ha⟩ := B.property
        obtain ⟨b,_,hb⟩ := B'.property
        rw [ha] at h₁ ⊢
        rw [hb] at h₂ ⊢
        exact comp_eq G h₁ h₂
      subst B'
      exact (hF B i).2 D hb E hb' x hx hx'
    let T : Fin (j + 1) × Fin m → Set (Finset V) := fun i =>
      Fin.cases (P i.2) (fun l => R (l,i.2)) i.1
    refine ⟨T, ?_, ?_⟩
    · rintro ⟨i,a⟩
      cases i using Fin.cases with
      | zero => exact hp a
      | succ l => exact hR (l,a)
    intro A hA ht ha
    by_cases hm : ∃ x ∈ A, x ∈ S
    · obtain ⟨i,D,hD,hsub⟩ := hcov A hA ht hm
      exact ⟨(0,i), D, hD, hsub⟩
    push Not at hm
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    let B : ↥C := ⟨component G (U \ S) x, x, ⟨hA hx, hm x hx⟩, rfl⟩
    have hxB : (↑A : Set V) ⊆ B.val := by
      intro y hy
      obtain ⟨p,hp,_⟩ := ht x hx y hy
      exact ⟨p, fun z hz => ⟨hA (hp z hz), hm _ (hp z hz)⟩⟩
    obtain ⟨⟨l,i⟩,D,hD,hsub⟩ := hcover B A hxB ht ha
    exact ⟨(l.succ,i), D, ⟨B,hD⟩, hsub⟩

private theorem cuts_to_layers {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {Δ r : ℝ} {m : ℕ} (hΔ : 0 < Δ) (h : LocalCut G Δ r m) :
    ∃ s : ℕ, (s : ℝ) ≤ m * logL (Fintype.card V) ∧
      ∃ P : Fin s → Finpartition (Finset.univ : Finset V), LayeredRadiusLE G true P r ∧
        ∀ A : Finset V, A.Nonempty → Tight G Δ A → ∃ i, ∃ B ∈ (P i).parts, A ⊆ B := by
  classical
  let j := max 1 (Nat.log 2 (Fintype.card V))
  have hj : (j : ℝ) ≤ logL (Fintype.card V) := by
    unfold j logL
    push_cast
    exact max_le_max le_rfl (by simpa using Real.natLog_le_logb (Fintype.card V) 2)
  have hsize : (Set.univ : Set V).ncard < 2 ^ (j + 1) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_right _ _)))
  obtain ⟨F,hF,hcov⟩ := descend h j Set.univ hsize
  have hne : ∀ i, ∀ B ∈ F i, B.Nonempty := by
    intro i B hb
    obtain ⟨c,hc,_⟩ := ((hF i).1 B hb).2
    exact ⟨c,hc⟩
  choose Q hQ hparts using fun i => complete_parts (F i) (hne i) (hF i).2
  let e := Fintype.equivFin (Fin j × Fin m)
  refine ⟨_, ?_, fun i => Q (e.symm i), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hj (by positivity)
  · intro i C hc
    rcases hparts _ C hc with hC | ⟨x,rfl⟩
    · exact ((hF _).1 C hC).2
    exact singleton_radius _ _ _
  · intro A hA ht
    by_cases ha : 2 ≤ A.card
    · obtain ⟨i,B,hb,hs⟩ := hcov _ (Set.subset_univ _) ht ha
      exact ⟨e i,B,by simpa using hQ i B hb,hs⟩
    obtain ⟨x,hx⟩ := hA
    obtain ⟨S,hs,P,_,hp⟩ := h {x}
    have hxS : x ∈ S := by
      by_contra hn
      have hx' : x ∈ ({x} : Set V) \ S := ⟨rfl,hn⟩
      have hsmall := hs.2 x hx'
      have hpos : 0 < (component G ({x} \ S) x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨x,SimpleGraph.Walk.nil,by simpa using hx'⟩
      change 2 * (component G ({x} \ S) x).ncard ≤ _ at hsmall
      rw [Set.ncard_singleton] at hsmall
      omega
    have hsing : A = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,
      fun y hy => Finset.card_le_one.mp (show A.card ≤ 1 by omega) y hy x hx⟩
    obtain ⟨i,_⟩ := hp A (by simp [hsing]) ht ⟨x,hx,hxS⟩
    let l : Fin j := ⟨0, by unfold j; omega⟩
    obtain ⟨C,hc,hm⟩ := (Q (l,i)).exists_mem (Finset.mem_univ x)
    exact ⟨e (l,i), C, by simpa using hc, by simpa [hsing] using hm⟩

private theorem from_tight {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V} {Δ α : ℝ}
    (hΔ : 0 < Δ) {s : ℕ} {P : Fin s → Finpartition (Finset.univ : Finset V)}
    (hr : LayeredRadiusLE G true P (α * Δ))
    (ht : ∀ A : Finset V, A.Nonempty → Tight G Δ A → ∃ i, ∃ B ∈ (P i).parts, A ⊆ B) :
    IsPairwiseCover G true Δ α P ∧ IsNeighborhoodCover G true (Δ / 2) (2 * α) P := by
  classical
  refine ⟨⟨hr, ?_⟩, ⟨by rw [show 2 * α * (Δ / 2) = α * Δ by ring]; exact hr, ?_⟩⟩
  · intro x y hxy
    obtain ⟨A,hx,hy,ha⟩ := footprint G x y hxy
    obtain ⟨i,B,hb,hh⟩ := ht A ⟨x,hx⟩ ha
    exact ⟨i,B,hb,hh hx,hh hy⟩
  · intro x
    let A := Finset.univ.filter fun y => G.dist x y ≤ ENNReal.ofReal (Δ / 2)
    have hm : ∀ y, y ∈ A ↔ G.dist x y ≤ ENNReal.ofReal (Δ / 2) := by simp [A]
    have hy : ∀ y ∈ A, Route G (↑A) x y (ENNReal.ofReal (Δ / 2)) := fun y hy =>
      route_ball G ((hm y).mp hy) ENNReal.ofReal_ne_top (fun z hz => (hm z).mpr hz)
    have ha : Tight G Δ A := by
      intro a ha b hb
      have h := route_add G (route_rev G (hy _ ha)) (hy _ hb)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h
      exact h
    obtain ⟨i,B,hb,hh⟩ := ht A ⟨x,(hm x).mpr (by simp [graph_self])⟩ ha
    exact ⟨i,B,hb,fun y h => hh ((hm y).mpr h)⟩

private theorem exp_bound {n s : ℕ} {p : ℝ} (hp : 0 < p) (hs : 3 * logL n / p ≤ s) :
    (n : ℝ) ^ 2 * Real.exp (-p * s) < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · norm_num
  have hn : 0 < (n : ℝ) := by positivity
  have hl : 1 ≤ logL n := le_max_left _ _
  have hlog : Real.log n ≤ logL n := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : Real.log n / Real.log 2 ≤ logL n := le_max_right _ _
    have hm : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact ((div_le_iff₀ h₂).mp hb).trans (mul_le_of_le_one_right (by linarith) hm)
  rw [← Real.exp_log (pow_pos hn 2), ← Real.exp_add, Real.exp_lt_one_iff, Real.log_pow]
  push_cast
  linarith [(div_le_iff₀ hp).mp hs]

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

private inductive Hops (B : Finset V) (c : V) : V → ℕ → Prop where
  | root (hc : c ∈ B) : Hops B c c 0
  | step {x y : V} {i : ℕ} (h : Hops B c x i) (hy : y ∈ B) (e : R x y) : Hops B c y (i + 1)

omit [DecidableEq V] in
private theorem enlarge {B C : Finset V} (hs : B ⊆ C) {c y : V} {i : ℕ}
    (h : Hops R B c y i) : Hops R C c y i := by
  induction h with
  | root hc => exact .root (hs hc)
  | step _ hy e ih => exact .step ih (hs hy) e

private def Layer (k : ℕ) (S : Finset V) : Prop :=
  ∃ P : Set (Finset V),
    (∀ x ∈ S, ∃ B ∈ P, x ∈ B) ∧
    (∀ B ∈ P, B ⊆ S ∧ ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) ∧
    (∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, ∀ y ∈ B, R x y → A = B)

omit [DecidableEq V] in
private theorem grow (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (D.card : ℝ) ≤ q * B.card ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc⟩ := hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j ≤ B.card ∧ (0 < j → q ^ j < B.card) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * B.card < D.card := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) < D.card := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, _, hBU, _, _, hb⟩ := aux k le_rfl
  exact (hb hk).not_ge ((Nat.cast_le.mpr (Finset.card_le_card hBU)).trans hsize)

private theorem phase (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (U.card : ℝ) ≤ q * S.card ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := grow R hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      ((Nat.cast_le.mpr (Finset.card_le_card hlt.1)).trans hsize)
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis, Nat.cast_add, mul_add]
      have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hDU)
      push_cast at heq
      linarith
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

private theorem pow_gap (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a * (a ^ k - b ^ k) ≤ k * a ^ k * (a - b) := by
  have ha := hb.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab k)
      (show 0 ≤ a * (a - b) from mul_nonneg ha (sub_nonneg.mpr hab))
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih ha, h]

private theorem decrease (k n m : ℕ) (hk : 0 < k) (hn : 0 < n) (hm : m ≤ n)
    (h : (n : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / k)) * ((n : ℝ) - m)) :
    (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / k) + 1 ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / k) := by
  let a := (n : ℝ) ^ ((1 : ℝ) / k)
  let b := (m : ℝ) ^ ((1 : ℝ) / k)
  have ha : a ^ k = n := by
    unfold a
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hb : b ^ k = m := by
    unfold b
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hab : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by positivity)
  have gap := pow_gap a b (by unfold b; positivity) hab k
  rw [ha, hb] at gap
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  change (n : ℝ) * (k * b + 1) ≤ (n : ℝ) * (k * a)
  change (n : ℝ) ≤ a * (n - (m : ℝ)) at h
  linarith

private theorem layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (U : Finset V) :
    ∃ Z : ℕ, (Z : ℝ) ≤ k * (U.card : ℝ) ^ ((1 : ℝ) / k) ∧
      ∃ f : V → ℕ, (∀ x ∈ U, f x < Z) ∧ ∀ i < Z, Layer R k (U.filter fun x => f x = i) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, by rw [Nat.cast_zero]; positivity, fun _ => 0, by simp⟩
    have hn := Finset.card_pos.mpr hU
    let q := (U.card : ℝ) ^ ((1 : ℝ) / k)
    have hq : 0 < q := by unfold q; positivity
    have hsize : q ^ k = U.card := by
      unfold q
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    obtain ⟨S, hS, hbig, hh⟩ := phase R hr hs k hk q hq U hsize.ge
    have hne : S.Nonempty := by
      by_contra! he
      rw [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hbig
      exact (show (0 : ℝ) < U.card by positivity).not_ge hbig
    have hlt := Finset.sdiff_ssubset hS hne
    obtain ⟨Z, hZ, f, hf, hL⟩ := ih (U \ S) hlt
    refine ⟨Z + 1, ?_, fun x => if x ∈ S then 0 else f x + 1, ?_, ?_⟩
    · have hdiff : (U.card : ℝ) - (U \ S).card = S.card := by
        have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hS)
        push_cast at heq
        linarith
      have hdec := decrease k U.card (U \ S).card hk hn (Finset.card_le_card hlt.1)
        (by rw [hdiff]; exact hbig)
      rw [Nat.cast_succ]
      exact (add_le_add hZ (le_refl 1)).trans hdec
    · intro x hx
      dsimp
      split
      · omega
      next hn => exact Nat.succ_lt_succ (hf x (Finset.mem_sdiff.mpr ⟨hx, hn⟩))
    · intro i hi
      cases i with
      | zero =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = 0) = S := by
          ext x
          by_cases hx : x ∈ S
          · simp [hx, hS hx]
          · simp [hx]
        rw [he]
        exact hh
      | succ i =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = i + 1) =
            (U \ S).filter (fun x => f x = i) := by
          ext x
          by_cases hx : x ∈ S <;> simp [hx]
        rw [he]
        exact hL i (by omega)

end Layers

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

omit [DecidableEq V] in
private theorem weightedGrow (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : ∀ B ⊆ U, ∀ c ∈ B, (∀ x ∈ B, Hops R B c x k) → (B.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (∑ x ∈ D, w x) ≤ q * ∑ x ∈ B, w x ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc, hmax⟩ := U.exists_max_image w hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j * w c ≤ (∑ x ∈ B, w x) ∧ (0 < j → q ^ j * w c < ∑ x ∈ B, w x) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * (∑ x ∈ B, w x) < ∑ x ∈ D, w x := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) * w c < ∑ x ∈ D, w x := by
        rw [pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, hcB, hBU, hB, _, hb⟩ := aux k le_rfl
  apply (hb hk).not_ge
  have h := Finset.sum_le_sum (s := B) (fun i hi => hmax i (hBU hi))
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hsize _ hBU c hcB hB) (hw c))

private theorem weightedPhase (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : ∀ B ⊆ U, ∀ c ∈ B, (∀ x ∈ B, Hops R B c x k) → (B.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (∑ x ∈ U, w x) ≤ q * (∑ x ∈ S, w x) ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := weightedGrow R w hw hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      (fun T hT => hsize T (hT.trans hlt.1))
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.sum_union dis, mul_add]
      linarith only [hsmall,hcard,Finset.sum_sdiff (f := w) hDU]
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

private theorem local_layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (s : ℕ)
    (U : Finset V) (hsize : ∀ B ⊆ U, ∀ c ∈ B, (∀ x ∈ B, Hops R B c x k) → (B.card : ℝ) ≤ q ^ k)
    (hsmall : (U.card : ℝ) * Real.exp (-q⁻¹ * s) < 1) :
    ∃ P : Fin s → Finset V, (∀ i, P i ⊆ U ∧ Layer R k (P i)) ∧ ∀ x ∈ U, ∃ i, x ∈ P i := by
  induction s generalizing U with
  | zero =>
    have hz : U.card < 1 := by simpa using hsmall
    have h := Finset.card_eq_zero.mp (show U.card = 0 by omega)
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [h]⟩
  | succ s ih =>
    obtain ⟨B,hB,hbig,hL⟩ := weightedPhase R (fun _ => 1) (fun _ => zero_le_one) hr hs k hk q hq U hsize
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hbig
    have hcard : ((U \ B).card : ℝ) ≤ U.card * Real.exp (-q⁻¹) := by
      have he := congrArg (fun z : ℕ => (z : ℝ)) (Finset.card_sdiff_add_card_eq_card hB)
      push_cast at he
      have hbound : (U.card : ℝ) * q⁻¹ ≤ B.card := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ hq).mpr (by rw [mul_comm]; exact hbig)
      linarith only [he,hbound,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q⁻¹)) (Nat.cast_nonneg U.card)]
    have hh : ((U \ B).card : ℝ) * Real.exp (-q⁻¹ * s) < 1 := by
      rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add] at hsmall
      exact (mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-q⁻¹ * s)).le).trans_lt (by linarith only [hsmall])
    obtain ⟨P,hP,hcov⟩ := ih (U \ B) (fun T hT => hsize T (hT.trans Finset.sdiff_subset)) hh
    refine ⟨Fin.cons B P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hB,hL⟩
      | succ i => exact ⟨(hP i).1.trans Finset.sdiff_subset,(hP i).2⟩
    intro x hx
    by_cases hb : x ∈ B
    · exact ⟨0,hb⟩
    obtain ⟨i,hi⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx,hb⟩)
    exact ⟨i.succ,hi⟩

private theorem bounded_layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (s : ℕ) (X : Finset V)
    (hsize : k * (X.card : ℝ) ^ ((1 : ℝ) / k) ≤ (s : ℝ)) :
    ∃ P : Fin s → Finset V, (∀ i, P i ⊆ X ∧ Layer R k (P i)) ∧ ∀ x ∈ X, ∃ i, x ∈ P i := by
  classical
  obtain ⟨Z, hz, f, hf, hL⟩ := layers R hr hs k hk X
  have hle : Z ≤ s := by exact_mod_cast hz.trans hsize
  refine ⟨fun i => X.filter fun x => f x = i.val, ?_, ?_⟩
  · intro i
    refine ⟨Finset.filter_subset _ _, ?_⟩
    by_cases h : i.val < Z
    · exact hL _ h
    have he : (X.filter fun x => f x = i.val) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact h (he ▸ hf x hx)
    simp only [he]
    exact ⟨∅,by simp⟩
  · intro x hx
    exact ⟨⟨f x,(hf x hx).trans_le hle⟩,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

end Layers

section DiskLayers
variable {V : Type} [DecidableEq V] [Fintype V] (G : WGraph V) (U : Set V) (r : ℝ)

private def Interacts (x y : V) := x = y ∨ ∃ z, z ∈ disk G U r x ∧ z ∈ disk G U r y

private theorem interacts_symm (x y : V) (h : Interacts G U r x y) : Interacts G U r y x := by
  rcases h with h | ⟨z,hx,hy⟩
  · exact Or.inl h.symm
  exact Or.inr ⟨z,hy,hx⟩

private theorem interact_dist (hr : 0 < r) {x y : V} (hx : x ∈ U) (h : Interacts G U r x y) :
    G.distIn U x y ≤ ENNReal.ofReal (2 * r) := by
  rcases h with rfl | ⟨z,hx,hy⟩
  · rw [intrinsic_self G hx]; exact bot_le
  rw [two_mul,ENNReal.ofReal_add hr.le hr.le]
  refine (intrinsic_tri G U x z y).trans (add_le_add ((disk_mem G U r _ _).mp hx) ?_)
  rw [intrinsic_symm]
  exact (disk_mem G U r _ _).mp hy

private noncomputable def spread (B : Finset V) := B.biUnion (disk G U r)

private theorem disk_in_spread {B : Finset V} {x : V} (hx : x ∈ B) :
    disk G U r x ⊆ spread G U r B := fun _ hz => Finset.mem_biUnion.mpr ⟨x,hx,hz⟩

private theorem spread_sub (B : Finset V) : (↑(spread G U r B) : Set V) ⊆ U := by
  intro z hz
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hz
  exact disk_sub G U r x hx

private theorem hop_route (hr : 0 < r) {B : Finset V} (hB : (↑B : Set V) ⊆ U)
    {c x : V} {i : ℕ} (h : Hops (Interacts G U r) B c x i) :
    x ∈ B ∧ Route G (↑(spread G U r B)) c x (ENNReal.ofReal (2 * i * r)) := by
  have aux : ∀ y ∈ B, ∀ z ∈ disk G U r y, Route G (↑(spread G U r B)) y z (ENNReal.ofReal r) :=
    fun _ hy _ hz => route_sub G (Finset.coe_subset.mpr (disk_in_spread G U r hy)) le_rfl (disk_route G hz)
  induction h with
  | root hc =>
    refine ⟨hc,.nil,?_,by simp [WGraph.walkWeight]⟩
    have hm : c ∈ disk G U r c := (disk_mem G _ _ _ _).mpr (by rw [intrinsic_self G (hB hc)]; exact bot_le)
    simpa using disk_in_spread G U r hc hm
  | @step a b i _ hb e ih =>
    refine ⟨hb,?_⟩
    rcases e with rfl | ⟨z,ha,hz⟩
    · exact route_sub G (Set.Subset.refl _) (ENNReal.ofReal_le_ofReal (by push_cast; nlinarith)) ih.2
    have hroute := route_add G (aux _ ih.1 z ha) (route_rev G (aux _ hb z hz))
    rw [Nat.cast_succ,show 2 * ((i : ℝ) + 1) * r = 2 * i * r + (r + r) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hr.le hr.le]
    exact route_add G ih.2 hroute

private theorem local_diameter (hr : 0 < r) {B : Finset V} (hB : (↑B : Set V) ⊆ U)
    {k : ℕ} {c : V} (h : ∀ x ∈ B, Hops (Interacts G U r) B c x k) :
    ∀ x ∈ B, ∀ y ∈ B, G.distIn U x y ≤ ENNReal.ofReal (4 * k * r) := by
  intro x hx y hy
  have h₁ := (hop_route G U r hr hB (h x hx)).2
  have h₂ := (hop_route G U r hr hB (h y hy)).2
  have hh := route_add G (route_rev G h₁) h₂
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show 2 * (k : ℝ) * r + 2 * k * r = 4 * k * r by ring] at hh
  exact route_le G (route_sub G (spread_sub G U r B) le_rfl hh)

private theorem make_batch (hr : 0 < r) {k : ℕ} {X : Finset V} (hX : (↑X : Set V) ⊆ U)
    (h : Layer (Interacts G U r) k X) :
    ∃ P, Batch G U ((2 * k - 1) * r) P ∧
      (∀ x ∈ X, ∃ B ∈ P, disk G U r x ⊆ B) ∧
      (∀ B ∈ P, ∀ z ∈ B, ∃ x ∈ X, z ∈ disk G U r x) := by
  obtain ⟨Q,hcov,hgood,hsep⟩ := h
  refine ⟨spread G U r '' Q, ⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨B,hb,rfl⟩
    obtain ⟨hs,c,hc,hpath⟩ := hgood _ hb
    have hu := (Finset.coe_subset.mpr hs).trans hX
    refine ⟨spread_sub G U r B,c,disk_in_spread G U r hc ?_,?_⟩
    · exact (disk_mem G _ _ _ _).mpr (by rw [intrinsic_self G (hu hc)]; exact bot_le)
    intro z hz
    obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i,hi,hops⟩ := hpath x hx
    have ha := (hop_route G U r hr hu hops).2
    have hh := route_sub G (Finset.coe_subset.mpr (disk_in_spread G U r hx)) le_rfl (disk_route G hm)
    refine (route_le G (route_add G ha hh)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hr.le]
    have hle : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ z hz hz'
    obtain ⟨x,hx,h₁⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨y,hy,h₂⟩ := Finset.mem_biUnion.mp hz'
    rw [hsep A ha B hb x hx y hy (Or.inr ⟨z,h₁,h₂⟩)]
  · intro x hx
    obtain ⟨B,hb,hx⟩ := hcov x hx
    exact ⟨_,⟨B,hb,rfl⟩,disk_in_spread G U r hx⟩
  · rintro _ ⟨B,hb,rfl⟩ z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    exact ⟨x,(hgood _ hb).1 hx,hz⟩

private def DiskCover (k s : ℕ) (X : Finset V) :=
  ∃ F : Fin s → Set (Finset V), (∀ i, Batch G U ((2 * k - 1) * r) (F i)) ∧
    ∀ x ∈ X, ∃ i, ∃ B ∈ F i, disk G U r x ⊆ B

private theorem cover_bounded (hr : 0 < r) {k s : ℕ} (hk : 0 < k) {X : Finset V}
    (hX : (↑X : Set V) ⊆ U) (hsize : k * (X.card : ℝ) ^ ((1 : ℝ) / k) ≤ (s : ℝ)) :
    ∃ F : Fin s → Set (Finset V), (∀ i, Batch G U ((2 * k - 1) * r) (F i)) ∧
      (∀ x ∈ X, ∃ i, ∃ B ∈ F i, disk G U r x ⊆ B) ∧
      (∀ i, ∀ B ∈ F i, ∀ z ∈ B, ∃ x ∈ X, z ∈ disk G U r x) := by
  obtain ⟨S,hS,hcov⟩ := bounded_layers (Interacts G U r) (fun _ => Or.inl rfl) (interacts_symm G U r) k hk s X hsize
  choose F hF hgood hsub using fun i => make_batch G U r hr
    ((Finset.coe_subset.mpr (hS i).1).trans hX) (hS i).2
  refine ⟨F,hF,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hcov x hx
    exact ⟨i,hgood i _ hi⟩
  · intro i B hb z hz
    obtain ⟨x,hx,hm⟩ := hsub i B hb z hz
    exact ⟨x,(hS i).1 hx,hm⟩

private theorem cover_local (hr : 0 < r) {k s : ℕ} (hk : 0 < k) {X : Finset V}
    (hX : (↑X : Set V) ⊆ U) {q : ℝ} (hq : 0 < q)
    (hsize : ∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, G.distIn U x y ≤ ENNReal.ofReal (4 * k * r)) →
      (B.card : ℝ) ≤ q ^ k) (hcount : 3 * q * logL (Fintype.card V) ≤ s) : DiskCover G U r k s X := by
  classical
  have hs : (X.card : ℝ) * Real.exp (-q⁻¹ * s) < 1 := by
    rcases X.eq_empty_or_nonempty with he | hx
    · simp [he]
    have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hx).trans_le (Finset.card_le_univ _)
    have hh := exp_bound (n := Fintype.card V) (s := s) (inv_pos.mpr hq) (by
      rw [div_inv_eq_mul]; linarith only [hcount])
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hh
    have h₁ : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hx).trans_le (Finset.card_le_univ _)
    exact (Nat.cast_le.mpr (Finset.card_le_univ X)).trans (by nlinarith)
  obtain ⟨S,hS,hcov⟩ := local_layers (Interacts G U r) (fun _ => Or.inl rfl) (interacts_symm G U r) k hk q hq s X
    (fun B hB _ _ h => hsize B hB (local_diameter G U r hr ((Finset.coe_subset.mpr hB).trans hX) h)) hs
  choose F hF hgood _ using fun i => make_batch G U r hr
    ((Finset.coe_subset.mpr (hS i).1).trans hX) (hS i).2
  refine ⟨F,hF,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hcov x hx
  exact ⟨i,hgood i _ hi⟩

private theorem cover_bands (hr : 0 < r) {k s : ℕ} (hk : 0 < k) {X : Finset V}
    (hX : (↑X : Set V) ⊆ U) (d : V → ℝ)
    (hd : ∀ x ∈ X, ∀ y ∈ X, Interacts G U r x y → |d x - d y| ≤ 2 * r)
    (hsize : ∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, |d x - d y| ≤ 2 * r) →
      (k : ℝ) * (B.card : ℝ) ^ ((1 : ℝ) / k) ≤ s) : DiskCover G U r k (3 * s) X := by
  classical
  let idx := fun x => ⌊d x / (2 * r)⌋
  let Y := fun j : ℤ => X.filter fun x => idx x = j
  have hY : ∀ j, Y j ⊆ X := fun j => Finset.filter_subset _ _
  have hsz : ∀ j, (k : ℝ) * ((Y j).card : ℝ) ^ ((1 : ℝ) / k) ≤ s := by
    intro j
    refine hsize _ (hY j) ?_
    have hi : ∀ x ∈ Y j, (j : ℝ) * (2 * r) ≤ d x ∧ d x < (j + 1 : ℝ) * (2 * r) := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      rw [← he]
      exact ⟨(le_div_iff₀ (by positivity)).mp (Int.floor_le _),
        (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)⟩
    intro x hx y hy
    exact abs_le.mpr ⟨by linarith [hi x hx, hi y hy],by linarith [hi x hx,hi y hy]⟩
  choose F hF hcov hsub using fun j => cover_bounded G U r hr hk
    ((Finset.coe_subset.mpr (hY j)).trans hX) (hsz j)
  let I := Fin 3 × Fin s
  let e : I ≃ Fin (3 * s) := Fintype.equivFinOfCardEq (by simp [I])
  let P := fun i : I => {B | ∃ j : ℤ, j % 3 = i.1.val ∧ B ∈ F j i.2}
  refine ⟨fun i => P (e.symm i), ?_, ?_⟩
  · intro i
    refine ⟨?_,?_⟩
    · rintro B ⟨j,_,hb⟩
      exact (hF j _).1 _ hb
    rintro B ⟨j,hj,hb⟩ C ⟨l,hl,hc⟩ z hz hz'
    obtain ⟨x,hx,ha⟩ := hsub j _ B hb z hz
    obtain ⟨y,hy,hb'⟩ := hsub l _ C hc z hz'
    have h₁ := hd x (hY j hx) y (hY l hy) (Or.inr ⟨z,ha,hb'⟩)
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hmod : idx x ≡ idx y [ZMOD ((3 : ℕ) : ℤ)] := by
      rw [hx',hy']; exact hj.trans hl.symm
    have hbin := bin_unique (by positivity : 0 < 2 * r) (m := 3) (R := r)
      (by push_cast; linarith) hmod h₁
    have he : j = l := hx'.symm.trans (hbin.trans hy')
    rw [← he] at hc
    exact (hF j _).2 B hb C hc z hz hz'
  · intro x hx
    obtain ⟨i,B,hb,hs⟩ := hcov (idx x) x (Finset.mem_filter.mpr ⟨hx,rfl⟩)
    let a : Fin 3 := ⟨(idx x % 3).toNat, by omega⟩
    refine ⟨e (a,i),B,?_,hs⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨idx x,by change idx x % 3 = ((idx x % 3).toNat : ℤ); omega,hb⟩

end DiskLayers

private theorem root_bound {k : ℕ} (hk : 0 < k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ 10 * k * y) : x ≤ (32 * y ^ ((1 : ℝ) / k)) ^ k := by
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h2 : (10 : ℝ) ≤ 16 ^ k := by
    have h' := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hk
    norm_num at h'
    linarith
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hy hk.ne', show (32 : ℝ) = 16 * 2 by norm_num,mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) hy)

private theorem bin_bound {V : Type} [Fintype V] [DecidableEq V]
    (c : ℕ) (f : Fin c → V → ℝ) (X : Fin c → Finset V) (w R : ℝ) (hw : 0 < w) (b : ℕ)
    (hb : 0 < b) (hwide : 2 * R ≤ ((b : ℝ) - 1) * w)
    (hu : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, ⌊f i x / w⌋ = ⌊f i y / w⌋ → x = y)
    (B : Finset V) (hB : B ⊆ Finset.univ.biUnion X)
    (hdiam : ∀ i, ∀ x ∈ B, x ∈ X i → ∀ y ∈ B, y ∈ X i → |f i x - f i y| ≤ 2 * R) :
    B.card ≤ c * b := by
  classical
  let Y := fun i => B ∩ X i
  have hs : B ⊆ Finset.univ.biUnion Y := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := Finset.mem_biUnion.mp (hB hx)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩
  have h₀ : (0 : ℤ) < b := by exact_mod_cast hb
  have hl : ∀ i, (Y i).card ≤ b := by
    intro i
    let g := fun x : V => (⌊f i x / w⌋ % b).toNat
    have hinj : Set.InjOn g (Y i) := by
      intro x hx y hy he
      obtain ⟨hx,hxi⟩ := Finset.mem_inter.mp hx
      obtain ⟨hy,hyi⟩ := Finset.mem_inter.mp hy
      have hmod : ⌊f i x / w⌋ ≡ ⌊f i y / w⌋ [ZMOD (b : ℤ)] := by
        unfold g at he
        unfold Int.ModEq
        have := Int.emod_nonneg ⌊f i x / w⌋ h₀.ne'
        have := Int.emod_nonneg ⌊f i y / w⌋ h₀.ne'
        omega
      exact hu i x hxi y hyi (bin_unique hw hwide hmod (hdiam i x hx hxi y hy hyi))
    refine (Finset.card_le_card_of_injOn (s := Y i) (t := Finset.range b) g ?_ hinj).trans_eq (Finset.card_range _)
    intro x _
    apply Finset.mem_range.mpr
    unfold g
    have := Int.emod_lt_of_pos ⌊f i x / w⌋ h₀
    omega
  refine ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)

private theorem bin_size (k c π : ℕ) (hk : 0 < k) (hc : c ≤ π) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (he : 0 < ε) :
    ∃ b : ℕ, 0 < b ∧ 4 * k * ((1 + ε) * Δ) ≤ ((b : ℝ) - 1) * (ε * Δ) ∧
      (c : ℝ) * b ≤ 10 * k * ((π : ℝ) / min ε 1) := by
  let a := min ε 1
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ ε := min_le_left _ _
  have h₂ : a ≤ 1 := min_le_right _ _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let b := ⌈8 * (k : ℝ) / a⌉₊
  have hlo : 8 * (k : ℝ) ≤ b * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hhi : (b : ℝ) < 8 * k / a + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨b+1,by omega,?_,?_⟩
  · push_cast
    have hpos : 0 ≤ (b : ℝ) * (ε - a) := by exact mul_nonneg (by positivity) (by linarith)
    have hh : 4 * (k : ℝ) * (1 + ε) ≤ b * ε := by
      have haux : 4 * (k : ℝ) * ((1 + ε) * a) ≤ 8 * k * ε := by
        have hsmall : (1 + ε) * a ≤ 2 * ε := by nlinarith
        linarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4 * (k : ℝ) by positivity)]
      apply le_of_mul_le_mul_right _ ha
      linarith only [haux, mul_le_mul_of_nonneg_right hlo he.le]
    linarith only [mul_le_mul_of_nonneg_right hh hΔ.le]
  · push_cast
    have hle : (b : ℝ) + 1 ≤ 10 * k / a := by
      apply (le_div_iff₀ ha).mpr
      field_simp at hhi
      linarith
    exact (mul_le_mul (Nat.cast_le.mpr hc) hle (by positivity) (by positivity)).trans_eq (by
      unfold a
      ring)

private theorem stage_net {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (U : Set V)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k π c : ℕ) (hk : 0 < k) (hc : c ≤ π)
    (Q : Fin c → Set V) (tree : Bool) {ρ : Option V}
    (hh : ∀ j, IsShortestPathSet G U (Q j) ρ ∧ (tree = true → ρ ≠ none)) :
    let r := (1 + ε) * Δ
    let q := 32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
    ∃ X : Finset V, (↑X : Set V) ⊆ U ∧
      (∀ A : Finset V, (↑A : Set V) ⊆ U → Tight G Δ A → (∃ j, ∃ x ∈ A, x ∈ Q j) →
        ∃ z ∈ X, A ⊆ disk G U r z) ∧
      (∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, G.distIn U x y ≤ ENNReal.ofReal (4 * k * r)) → (B.card : ℝ) ≤ q ^ k) ∧
      (tree = true → ∃ d : V → ℝ,
        (∀ x ∈ X, ∀ y ∈ X, Interacts G U r x y → |d x - d y| ≤ 2 * r) ∧
        ∀ B ⊆ X, (∀ x ∈ B, ∀ y ∈ B, |d x - d y| ≤ 2 * r) → (B.card : ℝ) ≤ q ^ k) := by
  classical
  intro r q
  let w := ε * Δ
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < r := by unfold r; positivity
  choose f z hcoord hroot hsub hz using fun i => near_centers G (hh i).1 w hw
  let N := fun i => Finset.univ.filter fun x => x ∈ Q i ∧ z i ⌊f i x / w⌋ = x
  let X := Finset.univ.biUnion N
  have hs : (↑X : Set V) ⊆ U := by
    intro x hx
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
    exact hsub i (Finset.mem_filter.mp h).2.1
  have hn : ∀ i, ∀ x ∈ N i, x ∈ Q i := fun _ _ hx => (Finset.mem_filter.mp hx).2.1
  have hu : ∀ i, ∀ x ∈ N i, ∀ y ∈ N i, ⌊f i x / w⌋ = ⌊f i y / w⌋ → x = y := by
    intro i x hx y hy h
    exact (Finset.mem_filter.mp hx).2.2.symm.trans ((congrArg (z i) h).trans (Finset.mem_filter.mp hy).2.2)
  obtain ⟨b,hb,hwide,hsize⟩ := bin_size k c π hk hc hΔ he
  have hbound : ∀ B ⊆ X, (∀ i, ∀ x ∈ B, x ∈ N i → ∀ y ∈ B, y ∈ N i → |f i x - f i y| ≤ 4 * k * r) →
      (B.card : ℝ) ≤ q ^ k := by
    intro B hB hdiam
    have h' : 2 * (2 * k * r) = 4 * k * r := by ring
    have h := bin_bound c f N w (2 * k * r) hw b hb (by rw [h']; exact hwide) hu B hB (by rw [h']; exact hdiam)
    apply root_bound hk (by positivity) (by positivity)
    refine le_trans ?_ hsize
    exact_mod_cast h
  refine ⟨X,hs,?_,?_,?_⟩
  · rintro A hA ht ⟨j,x,hx,hx'⟩
    obtain ⟨h₁,h₂,h₃⟩ := hz j x hx'
    let y := z j ⌊f j x / w⌋
    have hy : y ∈ N j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, congrArg (z j) h₂⟩
    refine ⟨y,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hy⟩,?_⟩
    intro v hv
    apply (disk_mem G U r y v).mpr
    rw [show r = w + Δ by unfold r w; ring, ENNReal.ofReal_add hw.le hΔ.le]
    exact (intrinsic_tri G U y x v).trans (add_le_add h₃ (route_le G (route_sub G hA le_rfl (ht x hx v hv))))
  · intro B hB hdiam
    apply hbound B hB
    intro i x hx hxi y hy hyi
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hcoord i x (hn i x hxi) y (hn i y hyi)).symm.trans_le (hdiam x hx y hy))
  · intro htree
    cases ρ with
    | none =>
      have hem : ∀ x, x ∉ X := by
        intro x hx
        obtain ⟨i,_⟩ := Finset.mem_biUnion.mp hx
        exact (hh i).2 htree rfl
      refine ⟨fun _ => 0,fun x hx => (hem x hx).elim,?_⟩
      intro B hB _
      exact hbound _ hB (fun _ x hx => (hem x (hB hx)).elim)
    | some a =>
      let d := fun x => (G.distIn U a x).toReal
      have hf : ∀ x ∈ X, G.distIn U a x ≠ ∞ := by
        intro x hx
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
        exact (hroot i a rfl x (hn _ _ hi)).2
      have hle : ∀ x ∈ X, ∀ y ∈ X, Interacts G U r x y → d y ≤ d x + 2 * r := by
        intro x hx y hy hxy
        have hc := interact_dist G U r hr (hs hx) hxy
        have h := (intrinsic_tri G U a x y).trans (add_le_add le_rfl hc)
        have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf _ hx,ENNReal.ofReal_ne_top⟩) h
        rw [ENNReal.toReal_add (hf _ hx) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at ht
        exact ht
      refine ⟨d,?_,?_⟩
      · intro x hx y hy hxy
        have h₁ := hle x hx y hy hxy
        have h₂ := hle y hy x hx (interacts_symm _ _ _ _ _ hxy)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      intro B hB hdiam
      apply hbound B hB
      intro i x hx hxi y hy hyi
      rw [(hroot i a rfl x (hn _ _ hxi)).1, (hroot i a rfl y (hn _ _ hyi)).1]
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact (hdiam x hx y hy).trans (by nlinarith)

private theorem vertex_cut {V : Type} [Fintype V] [DecidableEq V] {G : WGraph V}
    {s : ℕ} (hg : IsVertexSeparable G s) (Δ : ℝ) (hΔ : 0 < Δ) (k : ℕ) (hk : 0 < k) :
    LocalCut G Δ ((2 * k - 1) * Δ) ⌈k * (s : ℝ) ^ ((1 : ℝ) / k)⌉₊ := by
  classical
  intro U
  obtain ⟨S,hs,hcard⟩ := hg U (region G U) (region_sub G U)
  have hX : (↑S.toFinset : Set V) ⊆ U := by simpa using hs.1
  have hb : (k : ℝ) * (S.toFinset.card : ℝ) ^ ((1 : ℝ) / k) ≤ (⌈k * (s : ℝ) ^ ((1 : ℝ) / k)⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hle : S.toFinset.card ≤ s := by
      rw [← Set.ncard_coe_finset,Set.coe_toFinset]
      exact hcard
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity))
      (Nat.cast_nonneg _)
  obtain ⟨P,hP,hcov,_⟩ := cover_bounded G U Δ hΔ hk hX hb
  refine ⟨S,balanced_back G hs,P,hP,?_⟩
  rintro A hA ht ⟨x,hx,hxS⟩
  obtain ⟨i,B,hb,hs⟩ := hcov x (by simpa using hxS)
  refine ⟨i,B,hb,?_⟩
  intro y hy
  exact hs ((disk_mem G U Δ x y).mpr (route_le G (route_sub G hA le_rfl (ht x hx y hy))))

section Forests
open SimpleGraph
variable {V : Type}

private def arrows {β : Type} [LinearOrder β] (p : V → V) (r : V → β) : SimpleGraph V where
  Adj x y := (p x = y ∧ r y < r x) ∨ (p y = x ∧ r x < r y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by simp at h⟩

private theorem arrows_acyclic {β : Type} [LinearOrder β] (p : V → V) (r : V → β) :
    (arrows p r).IsAcyclic := by
  classical
  intro a w hw
  obtain ⟨x, hx, hm⟩ := w.support.toFinset.exists_max_image r
    ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  have hs := List.mem_toFinset.mp hx
  let t := w.rotate x hs
  have ht : t.IsCycle := hw.rotate hs
  have unique : ∀ y ∈ t.support, (arrows p r).Adj x y → p x = y := by
    intro y hy he
    have hle := hm y (List.mem_toFinset.mpr ((w.mem_support_rotate_iff x hs).mp hy))
    exact (he.resolve_right (fun h => hle.not_gt h.2)).1
  apply ht.snd_ne_penultimate
  exact (unique _ (t.getVert_mem_support _) (Walk.adj_snd ht.not_nil)).symm.trans
    (unique _ (t.getVert_mem_support _) (Walk.adj_penultimate ht.not_nil).symm)

private def Close (A : WForest V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ w : A.graph.Walk a b, (w.edges.map A.w).sum ≤ r

private theorem through_root (A : WForest V) {a b c : V} {r : ℝ≥0∞}
    (ha : Close A a c r) (hb : Close A b c r) : A.dist a b ≤ r + r := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  refine iInf_le_of_le (p.append q.reverse) ?_
  simpa using add_le_add hp hq

private theorem first_edge [Fintype V] (G : WGraph V) {U : Set V} {x z : V}
    (hne : x ≠ z) (hfin : G.distIn U x z ≠ ∞) :
    ∃ y ∈ U, G.graph.Adj x y ∧
      ENNReal.ofReal (G.w s(x, y)) + G.distIn U y z ≤ G.distIn U x z := by
  obtain ⟨p, hp, hw⟩ := route_min G le_rfl hfin
  cases p with
  | nil => exact (hne rfl).elim
  | @cons x y z he p =>
    have hmem : ∀ a ∈ p.support, a ∈ U := fun a ha => hp a (by simp [ha])
    refine ⟨y, hmem y p.start_mem_support, he, ?_⟩
    have hle : G.distIn U y z ≤ G.walkWeight p := iInf_le_of_le p (iInf_le _ hmem)
    exact (add_le_add le_rfl hle).trans (by simpa [WGraph.walkWeight] using hw)

private theorem spanning_bound (G : WGraph V) (A : WForest V) (h : A.IsSpanning G)
    (u v : V) : G.dist u v ≤ A.dist u v := by
  refine le_iInf fun p => iInf_le_of_le (p.mapLe h.1) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => h.2 e (p.edges_subset_edgeSet he))]

variable [Fintype V] [DecidableEq V]

private theorem strong_layer (G : WGraph V) (P : Finpartition (Finset.univ : Finset V)) (R : ℝ)
    (hrad : ∀ B ∈ P.parts, RadiusLE G true B R) :
    ∃ A : WForest V, A.IsSpanning G ∧
      ∀ x y, P.part x = P.part y → A.dist x y ≤ ENNReal.ofReal R + ENNReal.ofReal R := by
  classical
  have hcent : ∀ B : ↥P.parts, ∃ c ∈ B.val, ∀ x ∈ B.val,
      G.distIn B.val c x ≤ ENNReal.ofReal R := fun B => hrad B.val B.property
  choose center _ hbound using hcent
  let c := fun x : V => center ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩
  have heq : ∀ x y, P.part x = P.part y → c x = c y := fun _ _ h => congrArg center (Subtype.ext h)
  let d := fun x : V => G.distIn (P.part x) x (c x)
  have hd : ∀ x, d x ≤ ENNReal.ofReal R := by
    intro x
    have h := hbound ⟨P.part x, P.part_mem.mpr (Finset.mem_univ _)⟩ x (P.mem_part (Finset.mem_univ _))
    exact route_le G (route_rev G (route_min G h ENNReal.ofReal_ne_top))
  have hfin : ∀ x, d x ≠ ∞ := fun x => (hd x).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hparent : ∀ x, ∃ y, (x = c x ∧ y = x) ∨
      (G.graph.Adj x y ∧ c x = c y ∧ d y < d x ∧ ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x) := by
    intro x
    by_cases hx : x = c x
    · exact ⟨x, Or.inl ⟨hx, rfl⟩⟩
    obtain ⟨y, hy, he, hw⟩ := first_edge G hx (hfin x)
    have hy' := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hy
    have hc := heq y x hy'
    have hw' : ENNReal.ofReal (G.w s(x, y)) + d y ≤ d x := by
      simpa only [d, hy', hc] using hw
    have hp := ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr he))
    exact ⟨y, Or.inr ⟨he, hc.symm,
      (ENNReal.lt_add_right (hfin y) hp.ne').trans_le (by rw [add_comm]; exact hw'), hw'⟩⟩
  choose p hp using hparent
  have hgraph : arrows p d ≤ G.graph := by
    have hdir : ∀ x, d (p x) < d x → G.graph.Adj x (p x) := by
      intro x hx
      rcases hp x with ⟨_, h⟩ | h
      · rw [h] at hx
        exact (lt_irrefl _ hx).elim
      exact h.1
    intro x y he
    rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact hdir _ he
    · exact (hdir _ he).symm
  let A : WForest V := ⟨arrows p d, arrows_acyclic p d, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (edgeSet_mono hgraph he))⟩
  have reach : ∀ x, Close A x (c x) (d x) := by
    by_contra! hn
    let bad := Finset.univ.filter fun x => ¬ Close A x (c x) (d x)
    have hb : bad.Nonempty := by
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨x, hx, hmin⟩ := bad.exists_min_image d hb
    apply (Finset.mem_filter.mp hx).2
    rcases hp x with ⟨he, _⟩ | ⟨_, hc, hlt, hw⟩
    · rw [← he]
      exact ⟨Walk.nil, by simp⟩
    have hr : Close A (p x) (c (p x)) (d (p x)) := by
      by_contra h
      exact hlt.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    obtain ⟨w, hcost⟩ := hr
    rw [hc]
    have he : A.graph.Adj x (p x) := Or.inl ⟨rfl, hlt⟩
    refine ⟨.cons he w, ?_⟩
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    exact (add_le_add le_rfl hcost).trans hw
  refine ⟨A, ⟨hgraph, fun _ _ => rfl⟩, ?_⟩
  intro x y h
  have hy := reach y
  rw [← heq x y h] at hy
  obtain ⟨p, hp⟩ := reach x
  obtain ⟨q, hq⟩ := hy
  exact through_root A ⟨p, hp.trans (hd x)⟩ ⟨q, hq.trans (hd y)⟩

end Forests

private theorem extend_tree {V : Type} (G : WGraph V) (A : WForest V)
    (hc : G.graph.Connected) (hs : A.IsSpanning G) :
    ∃ B : WForest V, B.graph.Preconnected ∧ B.IsSpanning G ∧ ∀ u v, B.dist u v ≤ A.dist u v := by
  obtain ⟨T, hAT, hTG, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hs.1 A.acyclic
  let B : WForest V := ⟨T, ht.isAcyclic, fun e => ENNReal.ofReal (G.w e),
    fun e he => ENNReal.ofReal_pos.mpr (G.w_pos e (SimpleGraph.edgeSet_mono hTG he))⟩
  refine ⟨B, ht.preconnected, ⟨hTG, fun _ _ => rfl⟩, ?_⟩
  intro u v
  refine le_iInf fun p => iInf_le_of_le (p.mapLe hAT) ?_
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges, List.map_congr_left (l := p.edges)
    (fun e he => hs.2 e (p.edges_subset_edgeSet he))]

private theorem neighborhood_winner {V : Type} [Fintype V] [DecidableEq V]
    (G : WGraph V) (hc : G.graph.Connected) {Δ α : ℝ} {s : ℕ}
    (P : Fin s → Finpartition (Finset.univ : Finset V)) (h : IsNeighborhoodCover G true Δ α P) :
    ∃ S : Finset V, (Fintype.card V : ℝ) ≤ s * (S.card : ℝ) ∧
      ∃ T : WForest V, T.IsSpanning G ∧ T.graph.Preconnected ∧
        ∀ x ∈ S, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ → G.dist x y ≤ T.dist x y ∧
          T.dist x y ≤ ENNReal.ofReal (2 * α * Δ) := by
  classical
  let _ := hc.nonempty
  let X := fun i => Finset.univ.filter fun x =>
    ∃ C ∈ (P i).parts, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ → y ∈ C
  have hcover : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion X := by
    intro x _
    obtain ⟨i,hx⟩ := h.2 x
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := by
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨i,_⟩ := h.2 x
    exact ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => (X i).card) hne
  have hcard : Fintype.card V ≤ s * (X i).card := by
    have hh := ((Finset.card_le_card hcover).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum hi)
    simpa using hh
  obtain ⟨A,ha,hd⟩ := strong_layer G (P i) _ (h.1 i)
  obtain ⟨T,ht,hT,hle⟩ := extend_tree G A hc ha
  refine ⟨X i, by exact_mod_cast hcard,T,hT,ht,?_⟩
  intro x hx y hy
  obtain ⟨C,hc,hm⟩ := (Finset.mem_filter.mp hx).2
  have he := ((P i).part_eq_of_mem hc (hm x (by simp [graph_self]))).trans
    ((P i).part_eq_of_mem hc (hm y hy)).symm
  refine ⟨spanning_bound G _ hT x y, ((hle x y).trans (hd x y he)).trans_eq ?_⟩
  rw [show 2 * α * Δ = 2 * (α * Δ) by ring, ENNReal.ofReal_mul (p := 2) (by norm_num)]
  norm_num [two_mul]

section Prizes
variable {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (U : Set V)
    (r : ℝ) (A : V → Finset V)

private def Prize (J : Finset V) (q : ℝ) :=
  ∃ P, Batch G U r P ∧ ∃ K ⊆ J, (J.card : ℝ) ≤ q * K.card ∧
    ∀ i ∈ K, ∃ B ∈ P, A i ⊆ B

private theorem empty_prize (q : ℝ) : Prize G U r A ∅ q :=
  ⟨∅,batch_empty _ _ _,∅,by simp⟩

private theorem prize_add {J B C : Finset V} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : Prize G U r A B a) (hC : Prize G U r A C b) (hbj : B ⊆ J) (hcj : C ⊆ J)
    (hsize : J.card ≤ B.card + C.card) : Prize G U r A J (a + b) := by
  obtain ⟨P,hp,K,hk,hw,hh⟩ := hB
  obtain ⟨Q,hq,L,hl,hv,ht⟩ := hC
  have h : (J.card : ℝ) ≤ B.card + (C.card : ℝ) := by exact_mod_cast hsize
  rcases le_total (K.card : ℝ) (L.card : ℝ) with hle | hle
  · exact ⟨Q,hq,L,hl.trans hcj,by nlinarith,ht⟩
  · exact ⟨P,hp,K,hk.trans hbj,by nlinarith,hh⟩

private theorem prize_pick {J : Finset V} {ℓ : ℕ} (L : Fin ℓ → Finset V) {q : ℝ}
    (hq : 0 ≤ q) (hL : ∀ i, L i ⊆ J) (hcov : ∀ x ∈ J, ∃ i, x ∈ L i)
    (h : ∀ i, Prize G U r A (L i) q) : Prize G U r A J (ℓ * q) := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact empty_prize _ _ _ _ _
  obtain ⟨i,_⟩ := hcov x hx
  choose P hp K hk hw hh using h
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun j => (K j).card) ⟨i,Finset.mem_univ _⟩
  have hsub : J ⊆ Finset.univ.biUnion L := by
    intro x hx
    obtain ⟨l,hl⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hl⟩
  refine ⟨P j,hp j,K j,(hk j).trans (hL j),?_,hh j⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hl : (J.card : ℝ) ≤ ∑ i, ((L i).card : ℝ) := by exact_mod_cast hc
  refine hl.trans ((Finset.sum_le_sum (fun i hi => (hw i).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hj i hi)) hq))).trans_eq ?_)
  simp [mul_assoc]

private theorem prize_parallel {I : Type} [Fintype I] (B : I → Set V) (L : I → Finset V)
    {J : Finset V} {q : ℝ} (hq : 0 ≤ q) (hs : ∀ i, B i ⊆ U)
    (hd : ∀ i j, ∀ x ∈ B i, x ∈ B j → i = j)
    (hL : ∀ i, L i ⊆ J) (hmem : ∀ i x, x ∈ L i → x ∈ B i)
    (hcov : ∀ x ∈ J, ∃ i, x ∈ L i) (h : ∀ i, Prize G (B i) r A (L i) q) :
    Prize G U r A J q := by
  classical
  choose P hp K hk hw hh using h
  let T := {C | ∃ i, C ∈ P i}
  have ht : Batch G U r T := by
    refine ⟨?_,?_⟩
    · rintro C ⟨i,hi⟩
      exact ⟨((hp i).1 _ hi).1.trans (hs i),((hp i).1 _ hi).2⟩
    rintro C ⟨i,hi⟩ D ⟨j,hj⟩ x hx hy
    obtain rfl := hd i j x (((hp i).1 _ hi).1 hx) (((hp j).1 _ hj).1 hy)
    exact (hp i).2 C hi D hj _ hx hy
  have hsub : J ⊆ Finset.univ.biUnion L := by
    intro x hx
    obtain ⟨i,hi⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  refine ⟨T,ht,Finset.univ.biUnion K,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hL i (hk i hi)
  · have dis : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint K := by
      intro i _ j _ hne
      exact Finset.disjoint_left.mpr fun x hx hy => hne (hd i j x (hmem i x (hk i hx)) (hmem j x (hk j hy)))
    rw [Finset.card_biUnion dis, Nat.cast_sum, Finset.mul_sum]
    have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hl : (J.card : ℝ) ≤ ∑ i, ((L i).card : ℝ) := by exact_mod_cast hc
    exact hl.trans (Finset.sum_le_sum fun i _ => hw i)
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨C,hc,hx⟩ := hh i x hi
    exact ⟨C,⟨i,hc⟩,hx⟩

end Prizes

private theorem prize_stage {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WGraph V) (U : Set V) (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k π c : ℕ) (hk : 0 < k) (hc : c ≤ π)
    (Q : Fin c → Set V) (tree : Bool) {ρ : Option V}
    (hh : ∀ j, IsShortestPathSet G U (Q j) ρ ∧ (tree = true → ρ ≠ none))
    (A : V → Finset V) (J : Finset V)
    (hJ : ∀ i ∈ J, (↑(A i) : Set V) ⊆ U ∧ Tight G Δ (A i) ∧ ∃ j, ∃ x ∈ A i, x ∈ Q j) :
    Prize G U ((2 * k - 1) * ((1 + ε) * Δ)) A J (32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)) := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact empty_prize _ _ _ _ _
  obtain ⟨j,_⟩ := (hJ _ hx).2.2
  have hπ := (Nat.zero_lt_of_lt j.isLt).trans_le hc
  let q := 32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
  have hq : 0 < q := by unfold q; positivity
  let r := (1 + ε) * Δ
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨X,hX,hnet,hsize,_⟩ := stage_net G U Δ ε hΔ he k π c hk hc Q tree hh
  choose! f hf hcov using fun i hi => hnet (A i) (hJ i hi).1 (hJ i hi).2.1 (hJ i hi).2.2
  let w := fun z => ((J.filter fun i => f i = z).card : ℝ)
  have hw : ∀ z, 0 ≤ w z := fun _ => Nat.cast_nonneg _
  have hsum : ∀ Y : Finset V, ∑ z ∈ Y, w z = ((J.filter fun i => f i ∈ Y).card : ℝ) := by
    intro Y
    unfold w
    simp only [← Finset.sum_boole]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [eq_comm]
  obtain ⟨S,hS,hbig,hL⟩ := weightedPhase (Interacts G U r) w hw (fun _ => Or.inl rfl)
    (interacts_symm G U r) k hk q hq X (fun B hB _ _ h => hsize B hB
      (local_diameter G U r hr ((Finset.coe_subset.mpr hB).trans hX) h))
  obtain ⟨P,hP,hgood,_⟩ := make_batch G U r hr ((Finset.coe_subset.mpr hS).trans hX) hL
  rw [hsum,hsum,Finset.filter_true_of_mem hf] at hbig
  refine ⟨P,hP,_,Finset.filter_subset _ _,hbig,?_⟩
  intro i hi
  obtain ⟨hi,hfi⟩ := Finset.mem_filter.mp hi
  obtain ⟨B,hb,hs⟩ := hgood (f i) hfi
  exact ⟨B,hb,(hcov i hi).trans hs⟩

open scoped Classical in
private theorem prize_cut {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WGraph V) (U : Set V) (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k ℓ π : ℕ) (hk : 0 < k)
    (tree : Bool) (hg : IsLPiPathSeparable G ℓ π tree) (A : V → Finset V)
    (J : Finset V) (hj : ∀ i ∈ J, (↑(A i) : Set V) ⊆ U ∧ Tight G Δ (A i)) :
    ∃ S, IsBalancedSep G.graph U S ∧
      Prize G U ((2 * k - 1) * ((1 + ε) * Δ)) A (J.filter fun i => ∃ x ∈ A i, x ∈ S)
        (ℓ * (32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k))) := by
  classical
  let H := region G U
  obtain ⟨c,hc,Q,hq,hs⟩ := hg U H (region_sub G U)
  let W := fun i : Fin ℓ => U \ ⋃ (i' : Fin ℓ) (_ : i' < i), ⋃ j, Q i' j
  choose ρ hpaths using hq
  let S := ⋃ i, ⋃ j, Q i j
  let D := J.filter fun i => ∃ x ∈ A i, x ∈ S
  let L := fun i => D.filter fun a => (↑(A a) : Set V) ⊆ W i ∧ ∃ j, ∃ x ∈ A a, x ∈ Q i j
  refine ⟨S,balanced_back G hs,?_⟩
  refine prize_pick G U _ A L (by positivity) (fun _ => Finset.filter_subset _ _) ?_ ?_
  · intro a ha
    obtain ⟨ha',x,hx,hx'⟩ := Finset.mem_filter.mp ha
    simp only [S,Set.mem_iUnion] at hx'
    obtain ⟨i,j,hij⟩ := hx'
    let K := Finset.univ.filter fun k : Fin ℓ => ∃ l, ∃ y ∈ A a, y ∈ Q k l
    have hn : K.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,x,hx,hij⟩⟩
    let i₀ := K.min' hn
    refine ⟨i₀,Finset.mem_filter.mpr ⟨ha,?_,(Finset.mem_filter.mp (K.min'_mem hn)).2⟩⟩
    intro y hy
    refine ⟨(hj a ha').1 hy,?_⟩
    simp only [Set.mem_iUnion]
    rintro ⟨i,hi,j,hj⟩
    exact hi.not_ge (K.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,y,hy,hj⟩))
  intro i
  obtain ⟨P,hP,K,hK,hsize,hcov⟩ := prize_stage H (W i) Δ ε hΔ he k π (c i) hk (hc i)
    (Q i) tree (hpaths i) A (L i) (by
      intro a ha
      obtain ⟨ha,hs,hm⟩ := Finset.mem_filter.mp ha
      have hh := hj a (Finset.mem_filter.mp ha).1
      exact ⟨hs,region_tight G hh.1 hh.2,hm⟩)
  refine ⟨P,region_batch G ⟨?_,hP.2⟩,K,hK,hsize,hcov⟩
  exact fun B hb => ⟨fun _ hx => ((hP.1 B hb).1 hx).1,(hP.1 B hb).2⟩

private theorem prize_descend {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : WGraph V)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k ℓ π : ℕ) (hk : 0 < k)
    (tree : Bool) (hg : IsLPiPathSeparable G ℓ π tree) (A : V → Finset V)
    (ha : ∀ x, x ∈ A x) (ht : ∀ x, Tight G Δ (A x)) (j : ℕ) (U : Set V) (J : Finset V)
    (hu : U.ncard < 2 ^ j) (hj : ∀ i ∈ J, (↑(A i) : Set V) ⊆ U) :
    Prize G U ((2 * k - 1) * ((1 + ε) * Δ)) A J
      (j * (ℓ * (32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)))) := by
  classical
  induction j generalizing U J with
  | zero =>
    have hem : J = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hpos := (Set.ncard_pos (Set.toFinite U)).mpr ⟨x,hj x hx (ha x)⟩
      rw [pow_zero] at hu
      omega
    rw [hem]
    exact empty_prize _ _ _ _ _
  | succ j ih =>
    obtain ⟨S,hs,hcut⟩ := prize_cut G U Δ ε hΔ he k ℓ π hk tree hg A J (fun i hi => ⟨hj i hi,ht i⟩)
    let D := J.filter fun i => ¬ ∃ x ∈ A i, x ∈ S
    let C := {B | ∃ x ∈ U \ S, B = component G (U \ S) x}
    let L := fun B : ↥C => D.filter fun x => (↑(A x) : Set V) ⊆ B.val
    have hC : ∀ B : ↥C, B.val ⊆ U ∧ B.val.ncard < 2 ^ j := by
      rintro ⟨B, x,hx,rfl⟩
      refine ⟨fun _ h => (comp_sub G _ x h).1,?_⟩
      have hsmall : 2 * (component G (U \ S) x).ncard ≤ U.ncard := hs.2 x hx
      rw [pow_succ] at hu
      change (component G (U \ S) x).ncard < _
      omega
    let q := ℓ * (32 * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k))
    let r := (2 * k - 1) * ((1 + ε) * Δ)
    have hpr : Prize G U r A D (j * q) := by
      refine prize_parallel G U r A (fun B : ↥C => B.val) L (by unfold q; positivity)
        (fun B => (hC B).1) ?_ (fun _ => Finset.filter_subset _ _)
        (fun B x hx => (Finset.mem_filter.mp hx).2 (ha x)) ?_
        (fun B => ih B.val (L B) (hC B).2 (fun _ hx => (Finset.mem_filter.mp hx).2))
      · intro B B' x hx hx'
        apply Subtype.ext
        obtain ⟨a,_,ha⟩ := B.property
        obtain ⟨b,_,hb⟩ := B'.property
        rw [ha] at hx ⊢
        rw [hb] at hx' ⊢
        exact comp_eq G hx hx'
      · intro x hx
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
        have hx' : (↑(A x) : Set V) ⊆ U \ S := fun z hz => ⟨hj x h₁ hz,fun h => h₂ ⟨z,hz,h⟩⟩
        let B : ↥C := ⟨component G (U \ S) x,x,hx' (ha x),rfl⟩
        refine ⟨B,Finset.mem_filter.mpr ⟨hx,?_⟩⟩
        intro y hy
        obtain ⟨p,hp,_⟩ := ht x x (ha x) y hy
        exact ⟨p,fun _ h => hx' (hp _ h)⟩
    rw [Nat.cast_succ,add_mul (j : ℝ) 1,one_mul,add_comm ((j : ℝ) * _)]
    exact prize_add _ _ _ _ (by positivity) (by positivity) hcut hpr
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.card_filter_add_card_filter_not (s := J) (fun i => ∃ x ∈ A i, x ∈ S)).ge

private theorem weighted_tree {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)
    (Δ ε : ℝ) (hΔ : 0 < Δ) (he : 0 < ε) (k ℓ π : ℕ) (hk : 0 < k) (hc : G.graph.Connected)
    (tree : Bool) (hg : IsLPiPathSeparable G ℓ π tree) :
    let L := logL (Fintype.card V)
    let size := 192 * ℓ * (if tree then L else L ^ 2) * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k)
    ∃ S : Finset V, (Fintype.card V : ℝ) ≤ size * S.card ∧
      ∃ T : WForest V, T.IsSpanning G ∧ T.graph.Preconnected ∧
        ∀ x ∈ S, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ → G.dist x y ≤ T.dist x y ∧
          T.dist x y ≤ ENNReal.ofReal ((8 * k - 4) * (1 + ε) * Δ) := by
  classical
  let _ := hc.nonempty
  intro L size
  let A := fun x => Finset.univ.filter fun y => G.dist x y ≤ ENNReal.ofReal Δ
  have ha : ∀ x, x ∈ A x := by simp [A,graph_self]
  have ht : ∀ x, Tight G (2 * Δ) (A x) := by
    intro x a ha b hb
    have h₀ : ∀ y ∈ A x, Route G (↑(A x)) x y (ENNReal.ofReal Δ) := fun y hy =>
      route_ball G (Finset.mem_filter.mp hy).2 ENNReal.ofReal_ne_top
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    rw [two_mul, ENNReal.ofReal_add hΔ.le hΔ.le]
    exact route_add G (route_rev G (h₀ a ha)) (h₀ b hb)
  let j := Nat.log 2 (Fintype.card V) + 1
  obtain ⟨P,hP,S,_,hsize,hcov⟩ := prize_descend G (2 * Δ) ε (by positivity) he k ℓ π hk tree hg A ha ht j
    Set.univ Finset.univ (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact Nat.lt_pow_succ_log_self (by norm_num) _)
    (fun _ _ => Set.subset_univ _)
  rw [Finset.card_univ] at hsize
  have h₁ : 1 ≤ L := le_max_left _ _
  have hj : (j : ℝ) ≤ 2 * L := by
    have h₀ : (Nat.log 2 (Fintype.card V) : ℝ) ≤ L :=
      le_trans (by simpa using Real.natLog_le_logb (Fintype.card V) 2) (le_max_right _ _)
    unfold j
    push_cast
    linarith
  have hle : 32 * (j : ℝ) ≤ 192 * (if tree then L else L ^ 2) := by split <;> nlinarith
  refine ⟨S,hsize.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)),?_⟩
  · unfold size
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ (ℓ : ℝ) * ((π : ℝ) / min ε 1) ^ ((1 : ℝ) / k) by positivity)]
  obtain ⟨Q,hQ,hparts⟩ := complete_parts P (by
    intro B hb
    obtain ⟨c,hc,_⟩ := (hP.1 B hb).2
    exact ⟨c,hc⟩) hP.2
  obtain ⟨F,hf,hcost⟩ := strong_layer G Q ((2 * k - 1) * ((1 + ε) * (2 * Δ))) (by
    intro B hb
    rcases hparts B hb with hm | ⟨x,rfl⟩
    · exact (hP.1 B hm).2
    exact singleton_radius _ _ _)
  obtain ⟨T,ht,hT,hmono⟩ := extend_tree G F hc hf
  refine ⟨T,hT,ht,?_⟩
  intro x hx y hy
  obtain ⟨B,hb,hs⟩ := hcov x hx
  have hmem := hQ B hb
  have heq := (Q.part_eq_of_mem hmem (hs (ha x))).trans
    (Q.part_eq_of_mem hmem (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩))).symm
  refine ⟨spanning_bound G _ hT x y, ((hmono x y).trans (hcost x y heq)).trans_eq ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 ≤ (2 * (k : ℝ) - 1) * ((1 + ε) * (2 * Δ)) := mul_nonneg (by linarith) (by positivity)
  rw [← ENNReal.ofReal_add hp hp]
  congr 1
  ring

private theorem witness_from_count {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V)
    {Δ α size : ℝ} (hΔ : 0 < Δ) (hα : 1 ≤ α) (hs : 0 ≤ size)
    (h : ∃ S : Finset V, (Fintype.card V : ℝ) ≤ size * S.card ∧
      ∃ T : WForest V, T.IsSpanning G ∧ T.graph.Preconnected ∧
        ∀ x ∈ S, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ → G.dist x y ≤ T.dist x y ∧
          T.dist x y ≤ ENNReal.ofReal (α * Δ)) :
    (∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ (Fintype.card V / size) α) ∧
    ∃ H : HST V, IsAlmostRamseyHST G H Δ (Fintype.card V / size) α := by
  obtain ⟨S,hcard,T,hT,ht,hcost⟩ := h
  have hcount : Fintype.card V / size ≤ (S.card : ℝ) := by
    rcases hs.eq_or_lt with h | h
    · simp [← h]
    exact (div_le_iff₀ h).mpr (by rw [mul_comm]; exact hcard)
  refine ⟨⟨T,hT,ht,S,hcount,hcost⟩,?_⟩
  let H : HST V := {
    leaves := Set.univ
    ρ := fun x y => if x = y then 0 else ENNReal.ofReal Δ
    self := by simp
    symm := by intro x y; simp [eq_comm]
    ultra := by intro x _ y _ z _; split_ifs <;> first | exact bot_le | exact le_max_left _ _ | exact le_max_right _ _ | grind
    off := by simp }
  refine ⟨H, rfl, S, hcount, ?_⟩
  intro u _ v huv
  simp only [H]
  split
  next he => simp [he, graph_self]
  exact ⟨huv, ENNReal.ofReal_le_ofReal (by nlinarith)⟩

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (ℓ π s k : ℕ) (Δ ε : ℝ),
        0 < Δ → 0 < ε → 0 < k → G.graph.Connected →
        (IsLPiPathSeparable G ℓ π false →
          (∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * ℓ * logL (Fintype.card V) ^ 2) * ((π : ℝ) / min ε 1) ^ (-((1 : ℝ) / k))) ((8 * (k : ℝ) - 4) * (1 + ε))) ∧
            (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * ℓ * logL (Fintype.card V) ^ 2) * ((π : ℝ) / min ε 1) ^ (-((1 : ℝ) / k))) ((8 * (k : ℝ) - 4) * (1 + ε)))) ∧
        (IsLPiPathSeparable G ℓ π true →
          (∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * ℓ * logL (Fintype.card V)) * ((π : ℝ) / min ε 1) ^ (-((1 : ℝ) / k))) ((8 * (k : ℝ) - 4) * (1 + ε))) ∧
            (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * ℓ * logL (Fintype.card V)) * ((π : ℝ) / min ε 1) ^ (-((1 : ℝ) / k))) ((8 * (k : ℝ) - 4) * (1 + ε)))) ∧
        (IsVertexSeparable G s →
          (∃ T : WForest V, T.IsSpanning G ∧ IsAlmostRamseyTree G T Δ ((Fintype.card V : ℝ) / (C * k * logL (Fintype.card V)) * (s : ℝ) ^ (-((1 : ℝ) / k))) (8 * (k : ℝ) - 4)) ∧
            (∃ H : HST V, IsAlmostRamseyHST G H Δ ((Fintype.card V : ℝ) / (C * k * logL (Fintype.card V)) * (s : ℝ) ^ (-((1 : ℝ) / k))) (8 * (k : ℝ) - 4))) := by
  classical
  refine ⟨192,by norm_num,?_⟩
  intro V _ G ℓ π s k Δ ε hΔ he hk hc
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ logL (Fintype.card V) := le_max_left _ _
  have hα : 1 ≤ (8 * (k : ℝ) - 4) * (1 + ε) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_div]
    exact witness_from_count G hΔ hα (by positivity) (weighted_tree G Δ ε hΔ he k ℓ π hk hc false h)
  · intro h
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_div]
    exact witness_from_count G hΔ hα (by positivity) (weighted_tree G Δ ε hΔ he k ℓ π hk hc true h)
  · intro h
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,div_div]
    apply witness_from_count G hΔ (by linarith) (by positivity)
    obtain ⟨m,hm,P,hr,ht⟩ := cuts_to_layers (by positivity : 0 < 2 * Δ) (vertex_cut h _ (by positivity) k hk)
    have hn := (from_tight (by positivity : 0 < 2 * Δ) hr ht).2
    rw [show 2 * Δ / 2 = Δ by ring] at hn
    obtain ⟨S,hs,T,hT,hp,hcost⟩ := neighborhood_winner G hc P hn
    rw [show 2 * (2 * (2 * (k : ℝ) - 1)) = 8 * k - 4 by ring] at hcost
    refine ⟨S,hs.trans (mul_le_mul_of_nonneg_right (hm.trans ?_) (Nat.cast_nonneg _)), T,hT,hp,hcost⟩
    rw [mul_right_comm (192 * (k : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hL)
    rcases Nat.eq_zero_or_pos s with rfl | hs'
    · simp [Real.zero_rpow (show (k : ℝ)⁻¹ ≠ 0 by positivity)]
    have h₁ : 1 ≤ (s : ℝ) ^ ((1 : ℝ) / k) := Real.one_le_rpow (by exact_mod_cast hs') (by positivity)
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) * (s : ℝ) ^ ((1 : ℝ) / k)),
      one_le_mul_of_one_le_of_one_le hk' h₁]
