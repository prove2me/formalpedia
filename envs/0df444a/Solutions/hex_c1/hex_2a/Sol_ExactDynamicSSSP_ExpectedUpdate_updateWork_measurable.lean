-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.updateWork_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:33:54.066861+00:00
-- url     : https://prove2.me/submissions/32acb267-9cd7-4d21-b115-4886259cad4a

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

instance instMSOption {α : Type} [Countable α] : MeasurableSpace (Option α) := ⊤
instance instDMSOption {α : Type} [Countable α] : DiscreteMeasurableSpace (Option α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance instMSList {α : Type} [Countable α] : MeasurableSpace (List α) := ⊤
instance instDMSList {α : Type} [Countable α] : DiscreteMeasurableSpace (List α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

section Generic
variable {X Y Δ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Δ]

/-- A map that factors through a measurable map into a countable space with measurable
singletons is measurable. -/
theorem meas_factor [Countable Δ] [MeasurableSingletonClass Δ] (D : X → Δ) (hD : Measurable D)
    (F : X → Y) (hF : ∀ x y, D x = D y → F x = F y) : Measurable F := by
  intro S _
  have : F ⁻¹' S = D ⁻¹' (D '' (F ⁻¹' S)) := by
    ext x; constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      show F x ∈ S
      rw [← hF y x hyx]; exact hy
  rw [this]
  exact hD (Set.to_countable _).measurableSet

/-- Measurability by cases on the fibres of a measurable map into a countable space. -/
theorem meas_fibers {Δ : Type*} [MeasurableSpace Δ] [Countable Δ] [MeasurableSingletonClass Δ]
    (f : X → Δ) (hf : Measurable f) (F : X → Y)
    (h : ∀ b, ∃ g : X → Y, Measurable g ∧ ∀ a, f a = b → F a = g a) : Measurable F := by
  choose g hg hgF using h
  have : F = fun a => g (f a) a := funext fun a => hgF _ a rfl
  rw [this]
  have : Measurable (fun p : X × Δ => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hg b)
  exact this.comp (measurable_id.prodMk hf)

theorem meas_foldl {Ω σ β : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    (f : Ω → σ → β → σ) (hf : ∀ b, Measurable (fun p : Ω × σ => f p.1 p.2 b)) :
    ∀ (l : List β) (init : Ω → σ), Measurable init →
      Measurable (fun ω => l.foldl (f ω) (init ω))
  | [], init, hi => by simpa using hi
  | b :: l, init, hi => by
    simp only [List.foldl_cons]
    exact meas_foldl f hf l (fun ω => f ω (init ω) b) ((hf b).comp (measurable_id.prodMk hi))

theorem meas_update_pi {ι : Type*} [DecidableEq ι] {β : Type*} [MeasurableSpace β]
    {f : X → ι → β} {g : X → β} (hf : Measurable f) (hg : Measurable g) (i : ι) :
    Measurable (fun x => Function.update (f x) i (g x)) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hf

theorem meas_ite_set {p : X → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if p x then f x else g x) :=
  Measurable.ite hp hf hg

end Generic

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

/-! ## Graphs -/

/-- Real encoding of a graph: the extended weight matrix (`⊤` for an absent arc). -/
def genc (G : WDigraph n) : Fin n → Fin n → ℝ≥0∞ := fun x y => G.ewt x y

instance instMSGraph : MeasurableSpace (WDigraph n) := MeasurableSpace.comap genc inferInstance

theorem meas_genc : Measurable (genc : WDigraph n → _) := comap_measurable _

theorem meas_ewt (x y : Fin n) : Measurable (fun G : WDigraph n => G.ewt x y) :=
  (measurable_pi_apply y).comp ((measurable_pi_apply x).comp meas_genc)

theorem meas_graph_iff {X : Type*} [MeasurableSpace X] {f : X → WDigraph n} :
    Measurable f ↔ ∀ x y, Measurable (fun a => (f a).ewt x y) := by
  rw [measurable_comap_iff]
  constructor
  · intro h x y; exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp h)
  · intro h; rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro y; exact h x y

/-- The adjacency pattern. -/
def adj (G : WDigraph n) : Fin n → Fin n → Bool := fun x y => (G.wt x y).isSome

theorem isSome_iff_ewt (G : WDigraph n) (x y : Fin n) :
    (G.wt x y).isSome = true ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none]; simp
  · simp only [Option.isSome_some]; simp

theorem meas_adj : Measurable (adj : WDigraph n → _) := by
  rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro y
  apply measurable_to_bool
  have : (fun G : WDigraph n => adj G x y) ⁻¹' {true} = (fun G => G.ewt x y) ⁻¹' {⊤}ᶜ := by
    ext G; simp [adj, isSome_iff_ewt]
  rw [this]
  exact meas_ewt x y (measurableSet_singleton _).compl

theorem graph_factor {Y : Type*} [MeasurableSpace Y] (F : WDigraph n → Y)
    (hF : ∀ G G', adj G = adj G' → F G = F G') : Measurable F :=
  meas_factor adj meas_adj F hF

theorem adj_eq {G G' : WDigraph n} (h : adj G = adj G') (a b : Fin n) :
    (G.wt a b).isSome = (G'.wt a b).isSome := congrFun (congrFun h a) b

theorem meas_outList : Measurable (fun G : WDigraph n => fun x => G.outList x) :=
  graph_factor _ (fun G G' h => by
    funext x
    simp only [WDigraph.outList, WDigraph.Adj, adj_eq h])

theorem meas_inList : Measurable (fun G : WDigraph n => fun x => G.inList x) :=
  graph_factor _ (fun G G' h => by
    funext x
    simp only [WDigraph.inList, WDigraph.Adj, adj_eq h])

theorem meas_numArcs : Measurable (fun G : WDigraph n => G.numArcs) :=
  graph_factor _ (fun G G' h => by
    simp only [WDigraph.numArcs, WDigraph.arcs, WDigraph.Adj, adj_eq h])

theorem meas_wt_isSome (u v : Fin n) : Measurable (fun G : WDigraph n => (G.wt u v).isSome) :=
  (measurable_pi_apply v).comp ((measurable_pi_apply u).comp meas_adj)

theorem ewt_setArc (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0) (x y : Fin n) :
    (G.setArc u v o).ewt x y =
      if x = u ∧ y = v ∧ u ≠ v then (match o with | some w => (w : ℝ≥0∞) | none => ⊤)
      else G.ewt x y := by
  unfold WDigraph.ewt WDigraph.setArc
  dsimp only
  split_ifs <;> rfl

theorem meas_setArc_some {X : Type*} [MeasurableSpace X] {G : X → WDigraph n} {w : X → ℝ≥0}
    (hG : Measurable G) (hw : Measurable w) (u v : Fin n) :
    Measurable (fun a => (G a).setArc u v (some (w a))) := by
  rw [meas_graph_iff]; intro x y
  simp only [ewt_setArc]
  by_cases h : x = u ∧ y = v ∧ u ≠ v
  · simp only [h, and_self, if_true, ne_eq, not_false_eq_true]
    exact measurable_coe_nnreal_ennreal.comp hw
  · simp only [h, if_false]; exact (meas_ewt x y).comp hG

theorem meas_setArc_none {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    (hG : Measurable G) (u v : Fin n) :
    Measurable (fun a => (G a).setArc u v none) := by
  rw [meas_graph_iff]; intro x y
  simp only [ewt_setArc]
  by_cases h : x = u ∧ y = v ∧ u ≠ v
  · simp only [h, and_self, if_true, ne_eq, not_false_eq_true]; exact measurable_const
  · simp only [h, if_false]; exact (meas_ewt x y).comp hG

/-! ## Fibonacci heaps -/

abbrev HDisc (n : ℕ) := (Fin n → Bool) × (Fin n → Option (Fin n)) × (Fin n → List (Fin n)) ×
  (Fin n → Bool) × List (Fin n) × Option (Fin n)

/-- The discrete part of a heap. -/
def hdisc (h : FibHeap n) : HDisc n :=
  (h.present, h.parent, h.children, h.marked, h.roots, h.minimum)

instance instMSHeap : MeasurableSpace (FibHeap n) :=
  MeasurableSpace.comap (fun h : FibHeap n => (h.key, hdisc h)) inferInstance

theorem meas_heap_enc : Measurable (fun h : FibHeap n => (h.key, hdisc h)) := comap_measurable _

theorem meas_key : Measurable (fun h : FibHeap n => h.key) := meas_heap_enc.fst
theorem meas_hdisc : Measurable (fun h : FibHeap n => hdisc h) := meas_heap_enc.snd

theorem meas_key_apply (x : Fin n) : Measurable (fun h : FibHeap n => h.key x) :=
  (measurable_pi_apply x).comp meas_key

theorem meas_heap_iff {X : Type*} [MeasurableSpace X] {f : X → FibHeap n} :
    Measurable f ↔ Measurable (fun a => (f a).key) ∧ Measurable (fun a => hdisc (f a)) := by
  rw [measurable_comap_iff]
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

/-- A heap-valued map of the form `key ↦ key'` (measurable) with discrete part determined by a
discrete datum. -/
theorem meas_heap_of {X : Type*} [MeasurableSpace X] {Δ : Type*} [MeasurableSpace Δ] [Countable Δ]
    [MeasurableSingletonClass Δ] {f : X → FibHeap n} (D : X → Δ) (hD : Measurable D)
    (hk : Measurable (fun a => (f a).key)) (hd : ∀ a b, D a = D b → hdisc (f a) = hdisc (f b)) :
    Measurable f :=
  meas_heap_iff.2 ⟨hk, meas_factor D hD _ hd⟩

/-! ## Data-structure states and runs -/

instance instMSDS : MeasurableSpace (DS n) :=
  MeasurableSpace.comap (fun ds : DS n => (ds.graph, ds.src, ds.d, ds.par, ds.valid, ds.heap))
    inferInstance

theorem meas_ds_enc : Measurable
    (fun ds : DS n => (ds.graph, ds.src, ds.d, ds.par, ds.valid, ds.heap)) := comap_measurable _

@[fun_prop] theorem meas_ds_graph : Measurable (fun ds : DS n => ds.graph) := meas_ds_enc.fst
@[fun_prop] theorem meas_ds_src : Measurable (fun ds : DS n => ds.src) := meas_ds_enc.snd.fst
@[fun_prop] theorem meas_ds_d : Measurable (fun ds : DS n => ds.d) := meas_ds_enc.snd.snd.fst
@[fun_prop] theorem meas_ds_par : Measurable (fun ds : DS n => ds.par) :=
  meas_ds_enc.snd.snd.snd.fst
@[fun_prop] theorem meas_ds_valid : Measurable (fun ds : DS n => ds.valid) :=
  meas_ds_enc.snd.snd.snd.snd.fst
@[fun_prop] theorem meas_ds_heap : Measurable (fun ds : DS n => ds.heap) :=
  meas_ds_enc.snd.snd.snd.snd.snd

@[fun_prop] theorem meas_ds_mk {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    {s : X → Fin n} {d : X → Fin n → ℝ≥0∞} {p : X → Fin n → Option (Fin n)}
    {v : X → Fin n → Bool} {h : X → FibHeap n} (hG : Measurable G) (hs : Measurable s)
    (hd : Measurable d) (hp : Measurable p) (hv : Measurable v) (hh : Measurable h) :
    Measurable (fun a => DS.mk (G a) (s a) (d a) (p a) (v a) (h a)) :=
  measurable_comap_iff.2 (hG.prodMk (hs.prodMk (hd.prodMk (hp.prodMk (hv.prodMk hh)))))

abbrev DDisc (n : ℕ) := Fin n × (Fin n → Option (Fin n)) × (Fin n → Bool) ×
  (Fin n → Fin n → Bool) × HDisc n

/-- The discrete part of a state. -/
def ddisc (ds : DS n) : DDisc n := (ds.src, ds.par, ds.valid, adj ds.graph, hdisc ds.heap)

theorem meas_ddisc : Measurable (ddisc : DS n → DDisc n) :=
  meas_ds_src.prodMk (meas_ds_par.prodMk (meas_ds_valid.prodMk
    ((meas_adj.comp meas_ds_graph).prodMk (meas_hdisc.comp meas_ds_heap))))

instance instMSRun : MeasurableSpace (Run n) :=
  MeasurableSpace.comap (fun r : Run n => (r.ds, r.cost, r.processed, r.scanned)) inferInstance

theorem meas_run_enc : Measurable (fun r : Run n => (r.ds, r.cost, r.processed, r.scanned)) :=
  comap_measurable _

@[fun_prop] theorem meas_run_ds : Measurable (fun r : Run n => r.ds) := meas_run_enc.fst
@[fun_prop] theorem meas_run_cost : Measurable (fun r : Run n => r.cost) := meas_run_enc.snd.fst
@[fun_prop] theorem meas_run_processed : Measurable (fun r : Run n => r.processed) :=
  meas_run_enc.snd.snd.fst
@[fun_prop] theorem meas_run_scanned : Measurable (fun r : Run n => r.scanned) :=
  meas_run_enc.snd.snd.snd

@[fun_prop] theorem meas_run_mk {X : Type*} [MeasurableSpace X] {d : X → DS n} {c : X → ℕ}
    {P : X → Finset (Fin n)} {E : X → Finset (Fin n × Fin n)} (hd : Measurable d)
    (hc : Measurable c) (hP : Measurable P) (hE : Measurable E) :
    Measurable (fun a => Run.mk (d a) (c a) (P a) (E a)) :=
  measurable_comap_iff.2 (hd.prodMk (hc.prodMk (hP.prodMk hE)))

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem mset_factor {X Δ : Type*} [MeasurableSpace X] [MeasurableSpace Δ] [Countable Δ]
    [MeasurableSingletonClass Δ] (D : X → Δ) (hD : Measurable D) (p : X → Prop)
    (h : ∀ a b, D a = D b → p a = p b) : MeasurableSet {a | p a} :=
  measurableSet_setOfPred.2 (meas_factor D hD p h)

theorem meas_heap_disc (f : FibHeap n → FibHeap n) (hk : ∀ h, (f h).key = h.key)
    (hd : ∀ a b, hdisc a = hdisc b → hdisc (f a) = hdisc (f b)) : Measurable f :=
  meas_heap_of hdisc meas_hdisc (by simp only [hk]; exact meas_key) hd

theorem meas_offerMin (x : Fin n) : Measurable (fun h : FibHeap n => h.offerMin x) := by
  have hm : Measurable (fun h : FibHeap n => { h with minimum := some x }) :=
    meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc])
  refine meas_fibers (fun h : FibHeap n => h.minimum)
    (meas_factor hdisc meas_hdisc _ (fun a b hab => by simp_all [hdisc])) _ (fun b => ?_)
  cases b with
  | none => exact ⟨_, hm, fun h hh => by simp [FibHeap.offerMin, hh]⟩
  | some m =>
    refine ⟨fun h => if h.key x < h.key m then { h with minimum := some x } else h,
      Measurable.ite (measurableSet_lt (meas_key_apply x) (meas_key_apply m)) hm measurable_id,
      fun h hh => by simp [FibHeap.offerMin, hh]⟩

theorem meas_cut (x p : Fin n) : Measurable (fun h : FibHeap n => h.cut x p) :=
  meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc, FibHeap.cut])

theorem meas_link (x p : Fin n) : Measurable (fun h : FibHeap n => h.link x p) :=
  meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc, FibHeap.link])


theorem meas_hd {Y : Type*} [MeasurableSpace Y] (F : FibHeap n → Y)
    (h : ∀ a b, hdisc a = hdisc b → F a = F b) : Measurable F :=
  meas_factor hdisc meas_hdisc F h

theorem meas_joint {X Q Δ Y : Type*} [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace Δ]
    [MeasurableSpace Y] [Countable Δ] [MeasurableSingletonClass Δ] (F : Δ → Q → Y)
    (hF : ∀ b, Measurable (F b)) {q : X → Q} {b : X → Δ} (hq : Measurable q)
    (hb : Measurable b) : Measurable (fun x => F (b x) (q x)) := by
  have : Measurable (fun p : Q × Δ => F p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hF b)
  exact this.comp (hq.prodMk hb)

theorem meas_nat2 {X : Type*} [MeasurableSpace X] (f : ℕ → ℕ → ℕ) {a b : X → ℕ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => f (a x) (b x)) :=
  (measurable_of_countable (fun p : ℕ × ℕ => f p.1 p.2)).comp (ha.prodMk hb)

theorem meas_cascadingCut : ∀ (fuel : ℕ) (y : Fin n),
    Measurable (fun h : FibHeap n => FibHeap.cascadingCut fuel h y)
  | 0, y => by
    simp only [FibHeap.cascadingCut]; exact measurable_id.prodMk measurable_const
  | fuel + 1, y => by
    refine meas_fibers (fun h : FibHeap n => h.parent y)
      (meas_hd _ (fun a b h => by simp_all [hdisc])) _ (fun b => ?_)
    cases b with
    | none =>
      exact ⟨fun h => (h, 0), measurable_id.prodMk measurable_const,
        fun h hh => by simp [FibHeap.cascadingCut, hh]⟩
    | some z =>
      have hc := (meas_cascadingCut fuel z).comp (meas_cut y z)
      refine ⟨fun h => if h.marked y = true then
          ((FibHeap.cascadingCut fuel (h.cut y z) z).1,
            (FibHeap.cascadingCut fuel (h.cut y z) z).2 + 1)
        else ({ h with marked := Function.update h.marked y true }, 0), ?_,
        fun h hh => by simp [FibHeap.cascadingCut, hh]⟩
      refine Measurable.ite (mset_factor hdisc meas_hdisc _ (fun a b h => by simp_all [hdisc]))
        ?_ ?_
      · exact hc.fst.prodMk (hc.snd.add_const 1)
      · exact (meas_heap_disc (fun h : FibHeap n => { h with marked := Function.update h.marked y true })
          (fun _ => rfl) (fun a b hab => by simp_all [hdisc])).prodMk measurable_const

theorem meas_insert (x : Fin n) :
    Measurable (fun q : FibHeap n × ℝ≥0∞ => q.1.insert x q.2) := by
  unfold FibHeap.insert
  have h1 : Measurable (fun q : FibHeap n × ℝ≥0∞ => ({ q.1 with
      key := Function.update q.1.key x q.2,
      present := Function.update q.1.present x true,
      parent := Function.update q.1.parent x none,
      children := Function.update q.1.children x [],
      marked := Function.update q.1.marked x false, roots := x :: q.1.roots } : FibHeap n)) :=
    meas_heap_of (fun q : FibHeap n × ℝ≥0∞ => hdisc q.1) (meas_hdisc.comp measurable_fst)
      (meas_update_pi (meas_key.comp measurable_fst) measurable_snd x)
      (fun a b hab => by simp_all [hdisc])
  exact ((meas_offerMin x).comp h1).prodMk measurable_const

theorem meas_decreaseKey (x : Fin n) :
    Measurable (fun q : FibHeap n × ℝ≥0∞ => q.1.decreaseKey x q.2) := by
  have h1 : Measurable (fun q : FibHeap n × ℝ≥0∞ =>
      ({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n)) :=
    meas_heap_of (fun q : FibHeap n × ℝ≥0∞ => hdisc q.1) (meas_hdisc.comp measurable_fst)
      (meas_update_pi (meas_key.comp measurable_fst) measurable_snd x)
      (fun a b hab => by simp_all [hdisc])
  refine meas_fibers (fun q : FibHeap n × ℝ≥0∞ => q.1.parent x)
    ((meas_hd (fun h : FibHeap n => h.parent x) (fun a b h => by simp_all [hdisc])).comp
      measurable_fst) _ (fun b => ?_)
  cases b with
  | none =>
    exact ⟨fun q => (({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n).offerMin x, 1),
      ((meas_offerMin x).comp h1).prodMk measurable_const,
      fun a ha => by simp [FibHeap.decreaseKey, ha]⟩
  | some p =>
    have hc := (meas_cascadingCut (n + 1) p).comp ((meas_cut x p).comp h1)
    refine ⟨fun q => if q.2 < Function.update q.1.key x q.2 p then
        (((FibHeap.cascadingCut (n + 1)
          (({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n).cut x p) p).1).offerMin x,
          3 + (FibHeap.cascadingCut (n + 1)
          (({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n).cut x p) p).2)
      else ({ q.1 with key := Function.update q.1.key x q.2 }, 2), ?_,
      fun a ha => by simp [FibHeap.decreaseKey, ha]⟩
    refine Measurable.ite (measurableSet_lt measurable_snd ((meas_key_apply p).comp h1)) ?_ ?_
    · exact ((meas_offerMin x).comp hc.fst).prodMk (measurable_const.add hc.snd)
    · exact h1.prodMk measurable_const

abbrev Tbl (n : ℕ) := ℕ → Option (Fin n)

theorem meas_tableInsert : ∀ (fuel : ℕ) (r : Fin n) (d : ℕ),
    Measurable (fun q : FibHeap n × Tbl n => FibHeap.tableInsert fuel q.1 q.2 r d)
  | 0, r, d => by
    simp only [FibHeap.tableInsert]
    exact measurable_fst.prodMk ((meas_update_pi measurable_snd measurable_const d).prodMk
      measurable_const)
  | fuel + 1, r, d => by
    refine meas_fibers (fun q : FibHeap n × Tbl n => q.2 d)
      ((measurable_pi_apply d).comp measurable_snd) _ (fun b => ?_)
    cases b with
    | none =>
      exact ⟨fun q => (q.1, Function.update q.2 d (some r), d, 0),
        measurable_fst.prodMk ((meas_update_pi measurable_snd measurable_const d).prodMk
          measurable_const),
        fun q hq => by simp [FibHeap.tableInsert, hq]⟩
    | some o =>
      have hA := (meas_tableInsert fuel o (d + 1)).comp
        (((meas_link r o).comp measurable_fst).prodMk
          (meas_update_pi (g := fun _ => none) measurable_snd measurable_const d))
      have hB := (meas_tableInsert fuel r (d + 1)).comp
        (((meas_link o r).comp measurable_fst).prodMk
          (meas_update_pi (g := fun _ => none) measurable_snd measurable_const d))
      refine ⟨fun q => if q.1.key o < q.1.key r then
          ((FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).1,
           (FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).2.1,
           (FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).2.2.1,
           (FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).2.2.2
             + 1)
        else
          ((FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).1,
           (FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).2.1,
           (FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).2.2.1,
           (FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).2.2.2
             + 1), ?_, fun q hq => ?_⟩
      · refine Measurable.ite (measurableSet_lt ((meas_key_apply o).comp measurable_fst)
          ((meas_key_apply r).comp measurable_fst)) ?_ ?_
        · exact hA.fst.prodMk (hA.snd.fst.prodMk (hA.snd.snd.fst.prodMk
            (hA.snd.snd.snd.add_const 1)))
        · exact hB.fst.prodMk (hB.snd.fst.prodMk (hB.snd.snd.fst.prodMk
            (hB.snd.snd.snd.add_const 1)))
      · simp only [FibHeap.tableInsert, hq]
        split_ifs <;> rfl

theorem meas_consolidateRoots (fuel : ℕ) : ∀ l : List (Fin n),
    Measurable (fun q : FibHeap n × Tbl n × ℕ × ℕ =>
      FibHeap.consolidateRoots fuel l q.1 q.2.1 q.2.2.1 q.2.2.2)
  | [] => by
    simp only [FibHeap.consolidateRoots]
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      measurable_snd.snd.snd))
  | r :: rs => by
    simp only [FibHeap.consolidateRoots]
    have hT : Measurable (fun q : FibHeap n × Tbl n × ℕ × ℕ =>
        FibHeap.tableInsert fuel q.1 q.2.1 r (q.1.children r).length) :=
      meas_joint (fun d (q' : FibHeap n × Tbl n) => FibHeap.tableInsert fuel q'.1 q'.2 r d)
        (fun d => meas_tableInsert fuel r d) (measurable_fst.prodMk measurable_snd.fst)
        ((meas_hd (fun h : FibHeap n => (h.children r).length)
          (fun a b h => by simp_all [hdisc])).comp measurable_fst)
    exact (meas_consolidateRoots fuel rs).comp (hT.fst.prodMk (hT.snd.fst.prodMk
      ((meas_nat2 max measurable_snd.snd.fst (hT.snd.snd.fst.add_const 1)).prodMk
        (meas_nat2 (· + ·) (measurable_snd.snd.snd.add_const 1) hT.snd.snd.snd))))

theorem meas_filterMap_range :
    Measurable (fun p : Tbl n × ℕ => (List.range p.2).filterMap p.1) := by
  refine meas_fibers (fun p : Tbl n × ℕ => p.2) measurable_snd _ (fun m => ?_)
  refine ⟨fun p => (List.range m).filterMap p.1, ?_, fun p hp => by rw [hp]⟩
  refine meas_factor (fun p : Tbl n × ℕ => fun i : Fin m => p.1 i)
    (measurable_pi_lambda _ (fun i => (measurable_pi_apply (i : ℕ)).comp measurable_fst)) _
    (fun a b hab => ?_)
  apply List.filterMap_congr
  intro x hx
  have := congrFun hab ⟨x, List.mem_range.1 hx⟩
  exact this

theorem meas_deleteMin : Measurable (fun h : FibHeap n => h.deleteMin) := by
  refine meas_fibers (fun h : FibHeap n => h.minimum)
    (meas_hd _ (fun a b h => by simp_all [hdisc])) _ (fun b => ?_)
  cases b with
  | none =>
    exact ⟨fun h => (h, none, 1), measurable_id.prodMk measurable_const,
      fun h hh => by simp [FibHeap.deleteMin, hh]⟩
  | some z =>
    refine ⟨fun h => FibHeap.deleteMin { h with minimum := some z }, ?_, fun h hh => ?_⟩
    swap
    · congr 1
      cases h; simp_all
    simp only [FibHeap.deleteMin]
    have h1 : Measurable (fun h : FibHeap n => ({ h with
        present := Function.update h.present z false,
        children := Function.update h.children z [],
        parent := fun y => if y ∈ h.children z then none else h.parent y,
        marked := fun y => if y ∈ h.children z then false else h.marked y,
        roots := [], minimum := none } : FibHeap n)) :=
      meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc])
    have hR : Measurable (fun h : FibHeap n => FibHeap.consolidateRoots (n + 1)
        (h.roots.erase z ++ h.children z) ({ h with
        present := Function.update h.present z false,
        children := Function.update h.children z [],
        parent := fun y => if y ∈ h.children z then none else h.parent y,
        marked := fun y => if y ∈ h.children z then false else h.marked y,
        roots := [], minimum := none } : FibHeap n) (fun _ => none) 0 0) :=
      meas_joint (fun l (q : FibHeap n × Tbl n × ℕ × ℕ) =>
          FibHeap.consolidateRoots (n + 1) l q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun l => meas_consolidateRoots (n + 1) l)
        (h1.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))
        (meas_hd _ (fun a b h => by simp_all [hdisc]))
    have hN := meas_filterMap_range.comp (hR.snd.fst.prodMk hR.snd.snd.fst)
    have hF : ∀ l : List (Fin n), Measurable (fun h : FibHeap n =>
        l.foldl FibHeap.offerMin { h with roots := l }) := fun l =>
      meas_foldl (fun (_ : FibHeap n) (h' : FibHeap n) (b : Fin n) => h'.offerMin b)
        (fun b => (meas_offerMin b).comp measurable_snd) l _
        (meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc]))
    have hH := meas_joint (fun l (h : FibHeap n) => l.foldl FibHeap.offerMin { h with roots := l })
      hF hR.fst hN
    refine hH.prodMk (measurable_const.prodMk ?_)
    exact meas_nat2 (· + ·) (meas_nat2 (· + ·) (measurable_const.add
      (meas_hd (fun h : FibHeap n => (h.children z).length)
        (fun a b h => by simp_all [hdisc]))) hR.snd.snd.snd) hR.snd.snd.fst

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem meas_cf {X Δ Y : Type*} [MeasurableSpace X] [MeasurableSpace Δ] [MeasurableSpace Y]
    [Countable Δ] [MeasurableSingletonClass Δ] (F : Δ → Y) {g : X → Δ} (hg : Measurable g) :
    Measurable (fun x => F (g x)) :=
  (measurable_of_countable F).comp hg

theorem mset_cf {X Δ : Type*} [MeasurableSpace X] [MeasurableSpace Δ]
    [Countable Δ] [MeasurableSingletonClass Δ] (P : Δ → Prop) {g : X → Δ} (hg : Measurable g) :
    MeasurableSet {x | P (g x)} :=
  hg (Set.to_countable {d | P d}).measurableSet

theorem meas_present (y : Fin n) : Measurable (fun h : FibHeap n => h.present y) :=
  meas_hd (fun h : FibHeap n => h.present y) (fun a b h => by simp_all [hdisc])

abbrev RAcc (n : ℕ) := DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)

theorem meas_relaxArc (allowed : Bool) (x y : Fin n) :
    Measurable (relaxArc allowed x y : RAcc n → RAcc n) := by
  have hds : Measurable (fun acc : RAcc n => acc.1) := measurable_fst
  have hcand : Measurable (fun acc : RAcc n => acc.1.d x + acc.1.graph.ewt x y) :=
    ((measurable_pi_apply x).comp (meas_ds_d.comp hds)).add
      ((meas_ewt x y).comp (meas_ds_graph.comp hds))
  have hheap : Measurable (fun acc : RAcc n => acc.1.heap) := meas_ds_heap.comp hds
  have hc : Measurable (fun acc : RAcc n =>
      if acc.1.heap.present y = true then
        acc.1.heap.decreaseKey y (acc.1.d x + acc.1.graph.ewt x y)
      else acc.1.heap.insert y (acc.1.d x + acc.1.graph.ewt x y)) :=
    Measurable.ite (mset_cf (fun b : Bool => b = true) ((meas_present y).comp hheap))
      ((meas_decreaseKey y).comp (hheap.prodMk hcand))
      ((meas_insert y).comp (hheap.prodMk hcand))
  unfold relaxArc
  refine Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_lt hcand ((measurable_pi_apply y).comp (meas_ds_d.comp hds)))) ?_ ?_
  · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
        (meas_update_pi (meas_ds_d.comp hds) hcand y)
        (meas_cf (fun p : Fin n → Option (Fin n) => Function.update p y (some x))
          (meas_ds_par.comp hds)) (meas_ds_valid.comp hds) hc.fst
    · exact (measurable_snd.fst.add_const 2).add hc.snd
    · exact meas_cf (fun P : Finset (Fin n) => insert y P) measurable_snd.snd.fst
    · exact meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd.snd
  · exact hds.prodMk ((measurable_snd.fst.add_const 1).prodMk (measurable_snd.snd.fst.prodMk
      (meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd.snd)))

abbrev LSt (n : ℕ) := DS n × Finset (Fin n) × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)

theorem meas_relaxLoop (inc : Bool) (A : Finset (Fin n)) : ∀ fuel : ℕ,
    Measurable (fun X : LSt n => relaxLoop inc A fuel X.1 X.2.1 X.2.2.1 X.2.2.2.1 X.2.2.2.2)
  | 0 => by
    simp only [relaxLoop]
    exact meas_run_mk measurable_fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
      measurable_snd.snd.snd.snd
  | fuel + 1 => by
    have hds : Measurable (fun X : LSt n => X.1) := measurable_fst
    have hr : Measurable (fun X : LSt n => X.1.heap.deleteMin) :=
      meas_deleteMin.comp (meas_ds_heap.comp hds)
    refine meas_fibers (fun X : LSt n => (X.1.heap.deleteMin).2.1) hr.snd.fst _ (fun b => ?_)
    cases b with
    | none =>
      refine ⟨fun X => Run.mk { X.1 with heap := (X.1.heap.deleteMin).1 }
        (X.2.2.1 + (X.1.heap.deleteMin).2.2) X.2.2.2.1 X.2.2.2.2, ?_,
        fun X hX => by simp [relaxLoop, hX]⟩
      exact meas_run_mk (meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
        (meas_ds_d.comp hds) (meas_ds_par.comp hds) (meas_ds_valid.comp hds) hr.fst)
        (measurable_snd.snd.fst.add hr.snd.snd) measurable_snd.snd.snd.fst
        measurable_snd.snd.snd.snd
    | some x =>
      have hds1 : Measurable (fun X : LSt n => ({ X.1 with
          heap := (X.1.heap.deleteMin).1,
          valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n)) :=
        meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
          (meas_ds_d.comp hds) (meas_ds_par.comp hds)
          (meas_cf (fun v : Fin n → Bool => if inc then Function.update v x true else v)
            (meas_ds_valid.comp hds)) hr.fst
      have hF : ∀ q : List (Fin n) × Finset (Fin n) × Fin n, Measurable (fun X : LSt n =>
          relaxLoop inc A fuel
            (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).1
            (insert x q.2.1)
            (X.2.2.1 + (X.1.heap.deleteMin).2.2 + (if inc then 2 else 0) +
              (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.1)
            (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.2.1
            (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.2.2) := by
        intro q
        have hacc := meas_foldl (fun (_ : LSt n) (acc : RAcc n) (y : Fin n) => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
          (fun y => (meas_relaxArc _ x y).comp measurable_snd) q.1 _
          (hds1.prodMk ((measurable_const : Measurable (fun _ : LSt n => (0 : ℕ))).prodMk
            (measurable_snd.snd.snd.fst.prodMk
            measurable_snd.snd.snd.snd)))
        have hc' : Measurable (fun X : LSt n => X.2.2.1 + (X.1.heap.deleteMin).2.2 +
            (if inc then 2 else 0) + (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.1) :=
          ((measurable_snd.snd.fst.add hr.snd.snd).add_const _).add hacc.snd.fst
        have hT := hacc.fst.prodMk ((measurable_const : Measurable (fun _ : LSt n => insert x q.2.1)).prodMk
          (hc'.prodMk (hacc.snd.snd.fst.prodMk hacc.snd.snd.snd)))
        exact (meas_relaxLoop inc A fuel).comp hT
      refine ⟨_, meas_joint _ hF measurable_id
        ((((measurable_pi_apply x).comp (meas_outList.comp (meas_ds_graph.comp hds)))).prodMk
          (measurable_snd.fst.prodMk (meas_ds_src.comp hds))), fun X hX => ?_⟩
      simp only [relaxLoop, hX]
      rfl

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

noncomputable section

theorem meas_decUpdate (u v : Fin n) (b : Bool) :
    Measurable (fun p : DS n × ℝ≥0 => decUpdate p.1 u v p.2 b) := by
  have hds : Measurable (fun p : DS n × ℝ≥0 => p.1) := measurable_fst
  have hG' : Measurable (fun p : DS n × ℝ≥0 => p.1.graph.setArc u v (some p.2)) :=
    meas_setArc_some (meas_ds_graph.comp hds) measurable_snd u v
  have hds0 : Measurable (fun p : DS n × ℝ≥0 =>
      ({ p.1 with graph := p.1.graph.setArc u v (some p.2) } : DS n)) :=
    meas_ds_mk hG' (meas_ds_src.comp hds) (meas_ds_d.comp hds) (meas_ds_par.comp hds)
      (meas_ds_valid.comp hds) (meas_ds_heap.comp hds)
  have hcand : Measurable (fun p : DS n × ℝ≥0 => p.1.d u + (p.2 : ℝ≥0∞)) :=
    ((measurable_pi_apply u).comp (meas_ds_d.comp hds)).add
      (measurable_coe_nnreal_ennreal.comp measurable_snd)
  have hi : Measurable (fun p : DS n × ℝ≥0 => p.1.heap.insert v (p.1.d u + (p.2 : ℝ≥0∞))) :=
    (meas_insert v).comp ((meas_ds_heap.comp hds).prodMk hcand)
  have hds1 : Measurable (fun p : DS n × ℝ≥0 => ({ p.1 with
      graph := p.1.graph.setArc u v (some p.2),
      d := Function.update p.1.d v (p.1.d u + (p.2 : ℝ≥0∞)),
      par := Function.update p.1.par v (some u),
      heap := (p.1.heap.insert v (p.1.d u + (p.2 : ℝ≥0∞))).1 } : DS n)) :=
    meas_ds_mk hG' (meas_ds_src.comp hds) (meas_update_pi (meas_ds_d.comp hds) hcand v)
      (meas_cf (fun p : Fin n → Option (Fin n) => Function.update p v (some u))
        (meas_ds_par.comp hds)) (meas_ds_valid.comp hds) hi.fst
  simp only [decUpdate]
  refine Measurable.ite (mset_cf (fun s : Fin n => v = s) (meas_ds_src.comp hds)) ?_
    (Measurable.ite (measurableSet_lt hcand ((measurable_pi_apply v).comp (meas_ds_d.comp hds)))
      ?_ ?_)
  · exact meas_run_mk hds0 measurable_const measurable_const measurable_const
  · exact (meas_relaxLoop false ∅ (n + 1)).comp (hds1.prodMk (measurable_const.prodMk
      ((measurable_const.add hi.snd).prodMk (measurable_const.prodMk measurable_const))))
  · exact meas_run_mk hds0 measurable_const measurable_const measurable_const

abbrev BAcc (n : ℕ) := DS n × ℕ × Finset (Fin n × Fin n)

theorem meas_boundaryScan (A : Finset (Fin n)) (y x : Fin n) :
    Measurable (fun acc : BAcc n => boundaryScan A y acc x) := by
  have hds : Measurable (fun acc : BAcc n => acc.1) := measurable_fst
  have hcand : Measurable (fun acc : BAcc n => acc.1.d x + acc.1.graph.ewt x y) :=
    ((measurable_pi_apply x).comp (meas_ds_d.comp hds)).add
      ((meas_ewt x y).comp (meas_ds_graph.comp hds))
  unfold boundaryScan
  refine Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_lt hcand ((measurable_pi_apply y).comp (meas_ds_d.comp hds)))) ?_ ?_
  · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
        (meas_update_pi (meas_ds_d.comp hds) hcand y)
        (meas_cf (fun p : Fin n → Option (Fin n) => Function.update p y (some x))
          (meas_ds_par.comp hds)) (meas_ds_valid.comp hds) (meas_ds_heap.comp hds)
    · exact measurable_snd.fst.add_const 2
    · exact meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd
  · exact hds.prodMk ((measurable_snd.fst.add_const 1).prodMk
      (meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd))

/-- Pieces of Algorithm 3. -/
def ds1F (A : Finset (Fin n)) (G' : WDigraph n) (ds : DS n) : DS n :=
  { ds with graph := G',
            d := fun y => if y ∈ A then ⊤ else ds.d y,
            par := fun y => if y ∈ A then none else ds.par y,
            valid := fun y => if y ∈ A then false else ds.valid y }

def bndF (A : Finset (Fin n)) (L : Fin n → List (Fin n)) (ds1 : DS n) : BAcc n :=
  ((List.finRange n).filter fun y => decide (y ∈ A)).foldl
    (fun acc y => (L y).foldl (boundaryScan A y) acc) (ds1, 0, ∅)

def insF (A : Finset (Fin n)) (bnd : BAcc n) : FibHeap n × ℕ :=
  ((List.finRange n).filter fun y => decide (y ∈ A)).foldl
      (fun (acc : FibHeap n × ℕ) y =>
        if bnd.1.d y < ⊤ then
          let r := acc.1.insert y (bnd.1.d y)
          (r.1, acc.2 + 1 + r.2)
        else (acc.1, acc.2 + 1))
      (bnd.1.heap, 0)

def tailF (A : Finset (Fin n)) (c1 : ℕ) (bnd : BAcc n) : Run n :=
  let ins := insF A bnd
  let r := relaxLoop true A (n + 1) { bnd.1 with heap := ins.1 } ∅ (c1 + bnd.2.1 + ins.2) ∅
    bnd.2.2
  ⟨r.ds, r.cost + A.card, A, r.scanned⟩

theorem incUpdate_eq (ds : DS n) (u v : Fin n) (o : Option ℝ≥0) :
    incUpdate ds u v o =
      if ds.par v ≠ some u then
        ⟨{ ds with graph := ds.graph.setArc u v o }, 1 + (if o.isNone then 2 else 1), ∅, ∅⟩
      else tailF (subtree ds.src ds.par v)
        (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
          (if o.isNone then 2 else 1) + (subtree ds.src ds.par v).card)
        (bndF (subtree ds.src ds.par v) (fun y => (ds.graph.setArc u v o).inList y)
          (ds1F (subtree ds.src ds.par v) (ds.graph.setArc u v o) ds)) := rfl

theorem meas_ds1F (A : Finset (Fin n)) :
    Measurable (fun p : WDigraph n × DS n => ds1F A p.1 p.2) := by
  have hds : Measurable (fun p : WDigraph n × DS n => p.2) := measurable_snd
  unfold ds1F
  refine meas_ds_mk measurable_fst (meas_ds_src.comp hds) ?_
    (meas_cf (fun p : Fin n → Option (Fin n) => fun y => if y ∈ A then none else p y)
      (meas_ds_par.comp hds))
    (meas_cf (fun p : Fin n → Bool => fun y => if y ∈ A then false else p y)
      (meas_ds_valid.comp hds)) (meas_ds_heap.comp hds)
  rw [measurable_pi_iff]; intro y
  by_cases hy : y ∈ A
  · simp only [hy, if_true]; exact measurable_const
  · simp only [hy, if_false]; exact (measurable_pi_apply y).comp (meas_ds_d.comp hds)

theorem meas_bndF (A : Finset (Fin n)) (L : Fin n → List (Fin n)) : Measurable (bndF A L) := by
  unfold bndF
  refine meas_foldl (fun (_ : DS n) (acc : BAcc n) (y : Fin n) => (L y).foldl (boundaryScan A y) acc)
    (fun y => ?_) _ _ (measurable_id.prodMk measurable_const)
  exact meas_foldl (fun (_ : DS n × BAcc n) (acc : BAcc n) (x : Fin n) => boundaryScan A y acc x)
    (fun x => (meas_boundaryScan A y x).comp measurable_snd) (L y) _ measurable_snd

theorem meas_insF (A : Finset (Fin n)) : Measurable (insF A) := by
  unfold insF
  refine meas_foldl _ (fun y => ?_) _ _
    ((meas_ds_heap.comp measurable_fst).prodMk measurable_const)
  have hk : Measurable (fun p : BAcc n × (FibHeap n × ℕ) => p.1.1.d y) :=
    (measurable_pi_apply y).comp (meas_ds_d.comp (measurable_fst.comp measurable_fst))
  have hI := (meas_insert y).comp ((measurable_fst.comp measurable_snd).prodMk hk)
  refine Measurable.ite (measurableSet_lt hk measurable_const) ?_ ?_
  · exact hI.fst.prodMk ((measurable_snd.snd.add_const 1).add hI.snd)
  · exact measurable_snd.fst.prodMk (measurable_snd.snd.add_const 1)

theorem meas_tailF (A : Finset (Fin n)) :
    Measurable (fun p : ℕ × BAcc n => tailF A p.1 p.2) := by
  have hI : Measurable (fun p : ℕ × BAcc n => insF A p.2) := (meas_insF A).comp measurable_snd
  have hb : Measurable (fun p : ℕ × BAcc n => p.2.1) := measurable_snd.fst
  have hR : Measurable (fun p : ℕ × BAcc n => relaxLoop true A (n + 1)
      { p.2.1 with heap := (insF A p.2).1 } ∅ (p.1 + p.2.2.1 + (insF A p.2).2) ∅ p.2.2.2) :=
    (meas_relaxLoop true A (n + 1)).comp
    ((meas_ds_mk (meas_ds_graph.comp hb) (meas_ds_src.comp hb) (meas_ds_d.comp hb)
      (meas_ds_par.comp hb) (meas_ds_valid.comp hb) hI.fst).prodMk
      (measurable_const.prodMk (((measurable_fst.add measurable_snd.snd.fst).add hI.snd).prodMk
        (measurable_const.prodMk measurable_snd.snd.snd))))
  unfold tailF
  exact meas_run_mk (meas_run_ds.comp hR) ((meas_run_cost.comp hR).add_const _)
    measurable_const (meas_run_scanned.comp hR)

def incElse (ds : DS n) (u v : Fin n) (o : Option ℝ≥0) : Run n :=
  tailF (subtree ds.src ds.par v)
    (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
      (if o.isNone then 2 else 1) + (subtree ds.src ds.par v).card)
    (bndF (subtree ds.src ds.par v) (fun y => (ds.graph.setArc u v o).inList y)
      (ds1F (subtree ds.src ds.par v) (ds.graph.setArc u v o) ds))

theorem incUpdate_eq' (ds : DS n) (u v : Fin n) (o : Option ℝ≥0) :
    incUpdate ds u v o =
      if ds.par v ≠ some u then
        ⟨{ ds with graph := ds.graph.setArc u v o }, 1 + (if o.isNone then 2 else 1), ∅, ∅⟩
      else incElse ds u v o := rfl

theorem meas_incUpdate (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    {o : X → Option ℝ≥0} (hds : Measurable ds)
    (hG : Measurable (fun x => (ds x).graph.setArc u v (o x)))
    (hc : Measurable (fun x => (o x).isNone)) :
    Measurable (fun x => incUpdate (ds x) u v (o x)) := by
  have hcU : Measurable (fun x => if (o x).isNone = true then 2 else 1) :=
    meas_cf (fun b : Bool => if b = true then 2 else 1) hc
  simp only [incUpdate_eq']
  refine Measurable.ite (mset_cf (fun p : Fin n → Option (Fin n) => p v ≠ some u)
    (meas_ds_par.comp hds)) ?_ ?_
  · exact meas_run_mk (meas_ds_mk hG (meas_ds_src.comp hds) (meas_ds_d.comp hds)
      (meas_ds_par.comp hds) (meas_ds_valid.comp hds) (meas_ds_heap.comp hds))
      (measurable_const.add hcU) measurable_const measurable_const
  · have hb : Measurable (fun x => (subtree (ds x).src (ds x).par v,
        fun y => ((ds x).graph.setArc u v (o x)).inList y)) :=
      (meas_cf (fun q : Fin n × (Fin n → Option (Fin n)) => subtree q.1 q.2 v)
        ((meas_ds_src.comp hds).prodMk (meas_ds_par.comp hds))).prodMk (meas_inList.comp hG)
    refine meas_fibers _ hb _ (fun q => ?_)
    obtain ⟨A, L⟩ := q
    refine ⟨fun x => tailF A (1 + A.card + A.card + (if (o x).isNone then 2 else 1) + A.card)
        (bndF A L (ds1F A ((ds x).graph.setArc u v (o x)) (ds x))), ?_, fun x hx => ?_⟩
    · have hc1 : Measurable (fun x => 1 + A.card + A.card + (if (o x).isNone then 2 else 1) +
          A.card) := meas_cf (fun b : Bool => 1 + A.card + A.card + (if b then 2 else 1) + A.card) hc
      have hB : Measurable (fun x => bndF A L (ds1F A ((ds x).graph.setArc u v (o x)) (ds x))) :=
        (meas_bndF A L).comp ((meas_ds1F A).comp (hG.prodMk hds))
      have key := (meas_tailF A).comp (hc1.prodMk hB)
      exact key
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rfl

theorem mset_wt_none (u v : Fin n) {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    (hG : Measurable G) : MeasurableSet {x | (G x).wt u v = none} :=
  mset_factor (fun x => adj (G x)) (meas_adj.comp hG) (fun x => (G x).wt u v = none)
    (fun a b h => by rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none,
      adj_eq h])

theorem meas_apply_insert (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    {w : X → ℝ≥0} (hds : Measurable ds) (hw : Measurable w) :
    Measurable (fun x => applyUpdate (ds x) (.insert u v (w x))) := by
  simp only [applyUpdate]
  exact Measurable.ite ((MeasurableSet.const _).inter (mset_wt_none u v (meas_ds_graph.comp hds)))
    ((meas_decUpdate u v true).comp (hds.prodMk hw))
    (meas_run_mk hds measurable_const measurable_const measurable_const)

theorem meas_apply_delete (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    (hds : Measurable ds) :
    Measurable (fun x => applyUpdate (ds x) (.delete u v)) := by
  simp only [applyUpdate]
  have hs : MeasurableSet {x | ((ds x).graph.wt u v).isSome = true} :=
    mset_cf (fun G : Fin n → Fin n → Bool => G u v = true) (meas_adj.comp (meas_ds_graph.comp hds))
  exact Measurable.ite hs
    (meas_incUpdate u v hds (meas_setArc_none (meas_ds_graph.comp hds) u v) measurable_const)
    (meas_run_mk hds measurable_const measurable_const measurable_const)

theorem meas_apply_reweight (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    {w : X → ℝ≥0} (hds : Measurable ds) (hw : Measurable w) :
    Measurable (fun x => applyUpdate (ds x) (.reweight u v (w x))) := by
  have heq : (fun x => applyUpdate (ds x) (.reweight u v (w x))) = fun x =>
      if ((ds x).graph.wt u v).isSome = true then
        (if ((w x : ℝ≥0∞) ≤ (ds x).graph.ewt u v) then decUpdate (ds x) u v (w x) false
          else incUpdate (ds x) u v (some (w x)))
      else (⟨ds x, 1, ∅, ∅⟩ : Run n) := by
    funext x
    rcases h : (ds x).graph.wt u v with _ | w0
    · simp only [applyUpdate, h]; rfl
    · simp only [applyUpdate, h, Option.isSome_some, if_true, WDigraph.ewt, ENNReal.coe_le_coe]
  rw [heq]
  have hs : MeasurableSet {x | ((ds x).graph.wt u v).isSome = true} :=
    mset_cf (fun G : Fin n → Fin n → Bool => G u v = true) (meas_adj.comp (meas_ds_graph.comp hds))
  exact Measurable.ite hs
    (Measurable.ite (measurableSet_le (measurable_coe_nnreal_ennreal.comp hw)
        ((meas_ewt u v).comp (meas_ds_graph.comp hds)))
      ((meas_decUpdate u v false).comp (hds.prodMk hw))
      (meas_incUpdate u v hds (meas_setArc_some (meas_ds_graph.comp hds) hw u v)
        measurable_const))
    (meas_run_mk hds measurable_const measurable_const measurable_const)

theorem meas_initDS (s : Fin n) {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    (hG : Measurable G) : Measurable (fun x => initDS (G x) s) := by
  unfold initDS
  have hds0 : Measurable (fun x => (⟨G x, s, Function.update (fun _ => ⊤) s 0, fun _ => none,
      fun _ => true, ((FibHeap.empty : FibHeap n).insert s 0).1⟩ : DS n)) :=
    meas_ds_mk hG measurable_const measurable_const measurable_const measurable_const
      measurable_const
  have hR : Measurable (fun x => relaxLoop false ∅ (n + 1) (⟨G x, s,
      Function.update (fun _ => ⊤) s 0, fun _ => none,
      fun _ => true, ((FibHeap.empty : FibHeap n).insert s 0).1⟩ : DS n) ∅
      ((FibHeap.empty : FibHeap n).insert s 0).2 {s} ∅) :=
    (meas_relaxLoop false ∅ (n + 1)).comp (hds0.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_const))))
  exact meas_run_mk (meas_run_ds.comp hR)
    (((meas_run_cost.comp hR).add (meas_numArcs.comp hG)).add_const _)
    (meas_run_processed.comp hR) (meas_run_scanned.comp hR)

end

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem ewt_sgraph (g : Sample n) (x y : Fin n) :
    g.graph.ewt x y = if (x, y) ∈ g.1 ∧ x ≠ y then ((g.2 (x, y)).toNNReal : ℝ≥0∞) else ⊤ := by
  unfold WDigraph.ewt Sample.graph
  dsimp only
  split_ifs <;> rfl

theorem meas_sgraph : Measurable (fun g : Sample n => g.graph) := by
  rw [meas_graph_iff]; intro x y
  simp only [ewt_sgraph]
  exact Measurable.ite ((measurable_fst (measurableSet_mem_finset (x, y))).inter
    (MeasurableSet.const _))
    (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp
      ((measurable_pi_apply (x, y)).comp measurable_snd))) measurable_const

theorem meas_pick : Measurable (fun p : Finset (Fin n × Fin n) × ℝ => pick p.1 p.2) := by
  refine meas_joint (fun (S : Finset (Fin n × Fin n)) (U : ℝ) => pick S U) (fun S => ?_)
    measurable_snd measurable_fst
  unfold pick
  exact meas_cf (fun k : ℕ => S.toList[k]?)
    (Nat.measurable_floor.comp (measurable_id.mul_const _))

abbrev Om' (n : ℕ) := (Sample n × DS n) × ℝ × ℝ

theorem meas_step1 (k : UpdKind) :
    Measurable (fun z : Om' n => (stepSample k z.1.1 z.2.1 z.2.2).1) := by
  have hS : Measurable (fun z : Om' n => z.1.1.1) := measurable_fst.fst.fst
  have hW : Measurable (fun z : Om' n => z.1.1.2) := measurable_fst.fst.snd
  have hν : Measurable (fun z : Om' n => z.2.1) := measurable_snd.fst
  cases k with
  | delete =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨fun z => z.1.1, measurable_fst.fst, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => (z.1.1.1.erase a, z.1.1.2),
        (meas_cf (fun S : Finset (Fin n × Fin n) => S.erase a) hS).prodMk hW,
        fun z h => by simp [stepSample, h]⟩
  | insert =>
    refine meas_fibers (fun z : Om' n => pick (offDiagPairs n \ z.1.1.1) z.2.2)
      (meas_pick.comp ((meas_cf (fun S : Finset (Fin n × Fin n) => offDiagPairs n \ S) hS).prodMk
        measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨fun z => z.1.1, measurable_fst.fst, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => (insert a z.1.1.1, Function.update z.1.1.2 a z.2.1),
        (meas_cf (fun S : Finset (Fin n × Fin n) => insert a S) hS).prodMk
          (meas_update_pi hW hν a),
        fun z h => by simp [stepSample, h]⟩
  | resample =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨fun z => z.1.1, measurable_fst.fst, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => (z.1.1.1, Function.update z.1.1.2 a z.2.1),
        hS.prodMk (meas_update_pi hW hν a), fun z h => by simp [stepSample, h]⟩

theorem meas_step2 (k : UpdKind) {Y : Type*} [MeasurableSpace Y] (φ0 : Om' n → Y)
    (hφ0 : Measurable φ0) (Φ : Run n → Y) (hΦ : Measurable Φ) :
    Measurable (fun z : Om' n => Option.elim (stepSample k z.1.1 z.2.1 z.2.2).2.1 (φ0 z)
      (fun u => Φ (applyUpdate z.1.2 u))) := by
  have hS : Measurable (fun z : Om' n => z.1.1.1) := measurable_fst.fst.fst
  have hD : Measurable (fun z : Om' n => z.1.2) := measurable_fst.snd
  have hν : Measurable (fun z : Om' n => (z.2.1).toNNReal) :=
    measurable_real_toNNReal.comp measurable_snd.fst
  cases k with
  | delete =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨φ0, hφ0, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => Φ (applyUpdate z.1.2 (.delete a.1 a.2)),
        hΦ.comp (meas_apply_delete a.1 a.2 hD), fun z h => by simp [stepSample, h]⟩
  | insert =>
    refine meas_fibers (fun z : Om' n => pick (offDiagPairs n \ z.1.1.1) z.2.2)
      (meas_pick.comp ((meas_cf (fun S : Finset (Fin n × Fin n) => offDiagPairs n \ S) hS).prodMk
        measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨φ0, hφ0, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => Φ (applyUpdate z.1.2 (.insert a.1 a.2 (z.2.1).toNNReal)),
        hΦ.comp (meas_apply_insert a.1 a.2 hD hν), fun z h => by simp [stepSample, h]⟩
  | resample =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨φ0, hφ0, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => Φ (applyUpdate z.1.2 (.reweight a.1 a.2 (z.2.1).toNNReal)),
        hΦ.comp (meas_apply_reweight a.1 a.2 hD hν), fun z h => by simp [stepSample, h]⟩

theorem meas_procState (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) :
    ∀ t, Measurable (fun ω : Omega n H => procState s ops H ω t)
  | 0 => by
    simp only [procState]
    exact measurable_fst.prodMk (meas_run_ds.comp (meas_initDS s (meas_sgraph.comp measurable_fst)))
  | t + 1 => by
    by_cases ht : t < H
    · have e : (fun ω : Omega n H => procState s ops H ω (t + 1)) = fun ω =>
          ((stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩) (ω.2.2 ⟨t, ht⟩)).1,
           Option.elim (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
             (ω.2.2 ⟨t, ht⟩)).2.1 (procState s ops H ω t).2
             (fun u => (applyUpdate (procState s ops H ω t).2 u).ds)) := by
        funext ω
        rw [procState, dif_pos ht]
        dsimp only
        rcases (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
          (ω.2.2 ⟨t, ht⟩)).2.1 with _ | u <;> rfl
      rw [e]
      have hZ : Measurable (fun ω : Omega n H =>
          (procState s ops H ω t, ω.2.1 ⟨t, ht⟩, ω.2.2 ⟨t, ht⟩)) :=
        (meas_procState s ops H t).prodMk (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
          ((measurable_pi_apply _).comp measurable_snd.snd))
      have h1 := (meas_step1 (ops t)).comp hZ
      have h2 := (meas_step2 (ops t) (fun z : Om' n => z.1.2) measurable_fst.snd Run.ds
        meas_run_ds).comp hZ
      exact h1.prodMk h2
    · have e : (fun ω : Omega n H => procState s ops H ω (t + 1)) =
          fun ω => procState s ops H ω t := by
        funext ω; rw [procState, dif_neg ht]
      rw [e]; exact meas_procState s ops H t

end ExactDynamicSSSP.ExpectedUpdate.MSAux

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux in
theorem solution (n : ℕ) (s : Fin n) (ops : ℕ → UpdKind) (H t : ℕ) :
    Measurable (fun ω : Omega n H => updateWork s ops H ω t) := by
  by_cases ht : t < H
  · have e : (fun ω : Omega n H => updateWork s ops H ω t) = fun ω =>
        Option.elim (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
          (ω.2.2 ⟨t, ht⟩)).2.1 0 (fun u => (applyUpdate (procState s ops H ω t).2 u).cost) := by
      funext ω
      rw [updateWork, dif_pos ht]
      dsimp only
      rcases (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
        (ω.2.2 ⟨t, ht⟩)).2.1 with _ | u <;> rfl
    rw [e]
    have hZ : Measurable (fun ω : Omega n H =>
        (procState s ops H ω t, ω.2.1 ⟨t, ht⟩, ω.2.2 ⟨t, ht⟩)) :=
      (meas_procState s ops H t).prodMk (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd.snd))
    have h2 := (meas_step2 (ops t) (fun _ : Om' n => (0 : ℕ)) measurable_const Run.cost
      meas_run_cost).comp hZ
    exact h2
  · have e : (fun ω : Omega n H => updateWork s ops H ω t) = fun _ => 0 := by
      funext ω; rw [updateWork, dif_neg ht]
    rw [e]; exact measurable_const

