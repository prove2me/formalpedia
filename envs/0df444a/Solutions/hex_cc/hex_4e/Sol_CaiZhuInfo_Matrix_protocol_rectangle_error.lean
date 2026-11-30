-- Prove2me | solution 1 for CaiZhuInfo.Matrix.protocol_rectangle_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:24.800665+00:00
-- url     : https://prove2.me/submissions/cbcf3186-ce77-48f3-ae7a-7e28efd90527

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_RERR
open CaiZhuInfo.Matrix

def consA : (tree : CommunicationTree) → (List Bool → Bool) → List Bool → tree.Outcome → Prop
  | .leaf, _, _, _ => True
  | .alice zero _, a, h, .inl o => a h = false ∧ consA zero a (h ++ [false]) o
  | .alice _ one, a, h, .inr o => a h = true ∧ consA one a (h ++ [true]) o
  | .bob zero _, a, h, .inl o => consA zero a (h ++ [false]) o
  | .bob _ one, a, h, .inr o => consA one a (h ++ [true]) o

def consB : (tree : CommunicationTree) → (List Bool → Bool) → List Bool → tree.Outcome → Prop
  | .leaf, _, _, _ => True
  | .alice zero _, b, h, .inl o => consB zero b (h ++ [false]) o
  | .alice _ one, b, h, .inr o => consB one b (h ++ [true]) o
  | .bob zero _, b, h, .inl o => b h = false ∧ consB zero b (h ++ [false]) o
  | .bob _ one, b, h, .inr o => b h = true ∧ consB one b (h ++ [true]) o

theorem exec_iff : ∀ (tree : CommunicationTree) (a b : List Bool → Bool) (hist : List Bool)
    (o : tree.Outcome), tree.executeOutcome a b hist = o ↔ consA tree a hist o ∧ consB tree b hist o
  | .leaf, a, b, hist, o => by simp [consA, consB]; rfl
  | .alice zero one, a, b, hist, .inl o => by
      have ih := exec_iff zero a b (hist ++ [false]) o
      cases ha : a hist <;> simp [CommunicationTree.executeOutcome, consA, consB, ha] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .alice zero one, a, b, hist, .inr o => by
      have ih := exec_iff one a b (hist ++ [true]) o
      cases ha : a hist <;> simp [CommunicationTree.executeOutcome, consA, consB, ha] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .bob zero one, a, b, hist, .inl o => by
      have ih := exec_iff zero a b (hist ++ [false]) o
      cases hb : b hist <;> simp [CommunicationTree.executeOutcome, consA, consB, hb] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .bob zero one, a, b, hist, .inr o => by
      have ih := exec_iff one a b (hist ++ [true]) o
      cases hb : b hist <;> simp [CommunicationTree.executeOutcome, consA, consB, hb] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih

theorem exec_msgs : ∀ (tree : CommunicationTree) (a b : List Bool → Bool) (hist : List Bool),
    tree.execute a b hist = hist ++ tree.outcomeMessages (tree.executeOutcome a b hist)
  | .leaf, a, b, hist => by simp [CommunicationTree.execute, CommunicationTree.outcomeMessages]
  | .alice zero one, a, b, hist => by
      cases ha : a hist <;>
        simp [CommunicationTree.execute, CommunicationTree.executeOutcome,
          CommunicationTree.outcomeMessages, ha, exec_msgs zero, exec_msgs one]
  | .bob zero one, a, b, hist => by
      cases hb : b hist <;>
        simp [CommunicationTree.execute, CommunicationTree.executeOutcome,
          CommunicationTree.outcomeMessages, hb, exec_msgs zero, exec_msgs one]

theorem meas_consA {Ω : Type} [MeasurableSpace Ω] (A : Ω → List Bool → Bool)
    (hA : ∀ l, Measurable fun ω => A ω l) :
    ∀ (tree : CommunicationTree) (hist : List Bool) (o : tree.Outcome),
      MeasurableSet {ω | consA tree (A ω) hist o}
  | .leaf, hist, o => by simp [consA]
  | .alice zero one, hist, .inl o => by
      simp only [consA, Set.ofPred_and]
      exact ((hA hist) (measurableSet_singleton false)).inter (meas_consA A hA zero _ o)
  | .alice zero one, hist, .inr o => by
      simp only [consA, Set.ofPred_and]
      exact ((hA hist) (measurableSet_singleton true)).inter (meas_consA A hA one _ o)
  | .bob zero one, hist, .inl o => by
      simp only [consA]; exact meas_consA A hA zero _ o
  | .bob zero one, hist, .inr o => by
      simp only [consA]; exact meas_consA A hA one _ o

theorem meas_consB {Ω : Type} [MeasurableSpace Ω] (B : Ω → List Bool → Bool)
    (hB : ∀ l, Measurable fun ω => B ω l) :
    ∀ (tree : CommunicationTree) (hist : List Bool) (o : tree.Outcome),
      MeasurableSet {ω | consB tree (B ω) hist o}
  | .leaf, hist, o => by simp [consB]
  | .alice zero one, hist, .inl o => by
      simp only [consB]; exact meas_consB B hB zero _ o
  | .alice zero one, hist, .inr o => by
      simp only [consB]; exact meas_consB B hB one _ o
  | .bob zero one, hist, .inl o => by
      simp only [consB, Set.ofPred_and]
      exact ((hB hist) (measurableSet_singleton false)).inter (meas_consB B hB zero _ o)
  | .bob zero one, hist, .inr o => by
      simp only [consB, Set.ofPred_and]
      exact ((hB hist) (measurableSet_singleton true)).inter (meas_consB B hB one _ o)


section prot
variable {X Y Z : Type} (P : Protocol X Y Z)

def Aset (x : X) (r : P.shared.Carrier) (h : P.tree.Outcome) : Set P.privateA.Carrier :=
  {α | consA P.tree (P.sendA x r α) [] h}

def Bset (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) : Set P.privateB.Carrier :=
  {β | consB P.tree (P.sendB y r β) [] h}

def Bzset (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) (z : Z) :
    Set P.privateB.Carrier :=
  {β | consB P.tree (P.sendB y r β) [] h ∧ P.out y r β (P.tree.outcomeMessages h) = z}

def aF (r : P.shared.Carrier) (h : P.tree.Outcome) (x : X) : ℝ :=
  (P.privateA.law (Aset P x r h)).toReal

def bF (r : P.shared.Carrier) (h : P.tree.Outcome) (z : Z) (y : Y) : ℝ :=
  (P.privateB.law (Bzset P y r h z)).toReal

theorem mA (x : X) (r : P.shared.Carrier) (h : P.tree.Outcome) : MeasurableSet (Aset P x r h) :=
  meas_consA (fun α => P.sendA x r α)
    (fun l => (P.sendA_measurable x l).comp measurable_prodMk_left) P.tree [] h

theorem mB (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) : MeasurableSet (Bset P y r h) :=
  meas_consB (fun β => P.sendB y r β)
    (fun l => (P.sendB_measurable y l).comp measurable_prodMk_left) P.tree [] h

theorem mBz (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) (z : Z) :
    MeasurableSet (Bzset P y r h z) := by
  have h1 := mB P y r h
  have h2 : @Measurable _ Z inferInstance ⊤ (fun β => P.out y r β (P.tree.outcomeMessages h)) :=
    (P.out_measurable y (P.tree.outcomeMessages h)).comp measurable_prodMk_left
  have h3 : MeasurableSet {β | P.out y r β (P.tree.outcomeMessages h) = z} :=
    @h2 {z} MeasurableSpace.measurableSet_top
  exact h1.inter h3

theorem Bset_eq [Fintype Z] (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    Bset P y r h = ⋃ z ∈ (Finset.univ : Finset Z), Bzset P y r h z := by
  ext β; simp [Bset, Bzset]


theorem Bz_disj [Fintype Z] (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset Z)) (Bzset P y r h) := by
  intro z _ z' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro β h1 h2
  exact hne (h1.2.symm.trans h2.2)

theorem measB_sum [Fintype Z] (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    P.privateB.law (Bset P y r h) = ∑ z, P.privateB.law (Bzset P y r h z) := by
  rw [Bset_eq]
  exact measure_biUnion_finset (Bz_disj P y r h) (fun z _ => mBz P y r h z)

theorem outcome_set_eq (x : X) (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    {e : P.privateA.Carrier × P.privateB.Carrier |
      P.tree.executeOutcome (P.sendA x r e.1) (P.sendB y r e.2) [] = h} =
      Aset P x r h ×ˢ Bset P y r h := by
  ext e; simp only [Set.mem_ofPred_eq, Set.mem_prod, Aset, Bset]; exact exec_iff _ _ _ _ _

theorem kernel_eq [Fintype Z] (x : X) (y : Y) (r : P.shared.Carrier) (h : P.tree.Outcome) :
    P.outcomeKernel r x y h = aF P r h x * ∑ z, bF P r h z y := by
  unfold Protocol.outcomeKernel aF bF
  rw [outcome_set_eq, Measure.prod_prod, ENNReal.toReal_mul, measB_sum,
    ENNReal.toReal_sum (fun z _ => measure_ne_top _ _)]

theorem sum_one [Fintype Z] (x : X) (y : Y) (r : P.shared.Carrier) :
    ∑ h, ∑ z, aF P r h x * bF P r h z y = 1 := by
  have hk : ∀ h, ∑ z, aF P r h x * bF P r h z y = P.outcomeKernel r x y h := by
    intro h; rw [kernel_eq, Finset.mul_sum]
  simp only [hk]
  unfold Protocol.outcomeKernel
  rw [← ENNReal.toReal_sum (fun h _ => measure_ne_top _ _)]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P.tree.Outcome))
      (fun h => {e : P.privateA.Carrier × P.privateB.Carrier |
        P.tree.executeOutcome (P.sendA x r e.1) (P.sendB y r e.2) [] = h}) := by
    intro h _ h' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro e h1 h2
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ h ∈ (Finset.univ : Finset P.tree.Outcome), MeasurableSet
      {e : P.privateA.Carrier × P.privateB.Carrier |
        P.tree.executeOutcome (P.sendA x r e.1) (P.sendB y r e.2) [] = h} := by
    intro h _; rw [outcome_set_eq]; exact (mA P x r h).prod (mB P y r h)
  rw [← measure_biUnion_finset hdisj hmeas]
  have : (⋃ h ∈ (Finset.univ : Finset P.tree.Outcome), {e : P.privateA.Carrier × P.privateB.Carrier |
        P.tree.executeOutcome (P.sendA x r e.1) (P.sendB y r e.2) [] = h}) = Set.univ := by
    ext e; simp
  rw [this, measure_univ, ENNReal.toReal_one]


noncomputable def Tset [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) : Finset (P.tree.Outcome × Z) :=
  Finset.univ.filter fun hz => hz.2 ≠ f x y

theorem core [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier)
    (α : P.privateA.Carrier) (β : P.privateB.Carrier) :
    P.out y r β (P.tree.execute (P.sendA x r α) (P.sendB y r β) []) ≠ f x y ↔
      ∃ hz ∈ Tset P f x y, α ∈ Aset P x r hz.1 ∧ β ∈ Bzset P y r hz.1 hz.2 := by
  rw [exec_msgs, List.nil_append]
  constructor
  · intro hne
    have hc := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] _).1 rfl
    refine ⟨(P.tree.executeOutcome (P.sendA x r α) (P.sendB y r β) [],
      P.out y r β (P.tree.outcomeMessages
        (P.tree.executeOutcome (P.sendA x r α) (P.sendB y r β) []))), ?_, hc.1, hc.2, rfl⟩
    simp [Tset, hne]
  · rintro ⟨⟨h, z⟩, hT, hA, hB, hz⟩
    have he := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] h).2 ⟨hA, hB⟩
    simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [he, hz]; exact hT

theorem err_set_eq [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier) :
    {e : P.privateA.Carrier × P.privateB.Carrier |
      P.out y r e.2 (P.tree.execute (P.sendA x r e.1) (P.sendB y r e.2) []) ≠ f x y} =
      ⋃ hz ∈ Tset P f x y, Aset P x r hz.1 ×ˢ Bzset P y r hz.1 hz.2 := by
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
  exact core P f x y r e.1 e.2

theorem err_disj [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier) :
    Set.PairwiseDisjoint (↑(Tset P f x y))
      (fun hz : P.tree.Outcome × Z => Aset P x r hz.1 ×ˢ Bzset P y r hz.1 hz.2) := by
  rintro ⟨h, z⟩ _ ⟨h', z'⟩ _ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro ⟨α, β⟩ ⟨hA, hB⟩ ⟨hA', hB'⟩
  have e1 := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] h).2 ⟨hA, hB.1⟩
  have e2 := (exec_iff P.tree (P.sendA x r α) (P.sendB y r β) [] h').2 ⟨hA', hB'.1⟩
  have hh : h = h' := e1.symm.trans e2
  subst hh
  exact hne (Prod.ext rfl (hB.2.symm.trans hB'.2))

theorem err_real [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r : P.shared.Carrier) :
    ((P.privateA.law.prod P.privateB.law) {e : P.privateA.Carrier × P.privateB.Carrier |
      P.out y r e.2 (P.tree.execute (P.sendA x r e.1) (P.sendB y r e.2) []) ≠ f x y}).toReal =
      ∑ h, ∑ z, (if z = f x y then 0 else aF P r h x * bF P r h z y) := by
  rw [err_set_eq, measure_biUnion_finset (err_disj P f x y r)
    (fun hz _ => (mA P x r hz.1).prod (mBz P y r hz.1 hz.2)),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [Measure.prod_prod, ENNReal.toReal_mul]
  rw [Tset, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z = f x y <;> simp [hz, aF, bF]


theorem aF_meas (h : P.tree.Outcome) (x : X) : Measurable fun r => aF P r h x := by
  have hT : MeasurableSet {p : P.shared.Carrier × P.privateA.Carrier |
      consA P.tree (P.sendA x p.1 p.2) [] h} :=
    meas_consA (fun p : P.shared.Carrier × P.privateA.Carrier => P.sendA x p.1 p.2) (fun l => P.sendA_measurable x l) P.tree [] h
  exact (measurable_measure_prodMk_left hT).ennreal_toReal

theorem bF_meas (h : P.tree.Outcome) (z : Z) (y : Y) : Measurable fun r => bF P r h z y := by
  have h1 : MeasurableSet {p : P.shared.Carrier × P.privateB.Carrier |
      consB P.tree (P.sendB y p.1 p.2) [] h} :=
    meas_consB (fun p : P.shared.Carrier × P.privateB.Carrier => P.sendB y p.1 p.2) (fun l => P.sendB_measurable y l) P.tree [] h
  have h2 := P.out_measurable y (P.tree.outcomeMessages h)
  have h3 : MeasurableSet {p : P.shared.Carrier × P.privateB.Carrier |
      P.out y p.1 p.2 (P.tree.outcomeMessages h) = z} :=
    @h2 {z} MeasurableSpace.measurableSet_top
  exact (measurable_measure_prodMk_left (h1.inter h3)).ennreal_toReal

noncomputable def G [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y)
    (r : P.shared.Carrier) : ℝ :=
  ∑ h, ∑ z, (if z = f x y then 0 else aF P r h x * bF P r h z y)

theorem G_meas [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) :
    Measurable (G P f x y) := by
  unfold G
  refine Finset.measurable_sum _ fun h _ => Finset.measurable_sum _ fun z _ => ?_
  by_cases hz : z = f x y
  · simp only [hz, if_true]; exact measurable_const
  · simp only [hz, if_false]; exact (aF_meas P h x).mul (bF_meas P h z y)

theorem G_nonneg [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r) :
    0 ≤ G P f x y r := by
  unfold G
  refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem G_le [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) (r) :
    G P f x y r ≤ 1 := by
  rw [← sum_one P x y r]
  unfold G
  refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun z _ => ?_
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

theorem Sw_meas [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) :
    MeasurableSet {c : P.Coins | P.output x y c ≠ f x y} := by
  have heq : {c : P.Coins | P.output x y c ≠ f x y} = ⋃ hz ∈ Tset P f x y,
      ({c : P.Coins | consA P.tree (P.sendA x c.1 c.2.1) [] hz.1} ∩
        ({c : P.Coins | consB P.tree (P.sendB y c.1 c.2.2) [] hz.1} ∩
          {c : P.Coins | P.out y c.1 c.2.2 (P.tree.outcomeMessages hz.1) = hz.2})) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact core P f x y c.1 c.2.1 c.2.2
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun hz _ => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact meas_consA (fun c : P.Coins => P.sendA x c.1 c.2.1)
      (fun l => (P.sendA_measurable x l).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) P.tree [] hz.1
  · exact meas_consB (fun c : P.Coins => P.sendB y c.1 c.2.2)
      (fun l => (P.sendB_measurable y l).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) P.tree [] hz.1
  · have h2 : @Measurable _ Z inferInstance ⊤
        (fun c : P.Coins => P.out y c.1 c.2.2 (P.tree.outcomeMessages hz.1)) :=
      (P.out_measurable y (P.tree.outcomeMessages hz.1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact @h2 {hz.2} MeasurableSpace.measurableSet_top

theorem coins_real [Fintype Z] [DecidableEq Z] (f : X → Y → Z) (x : X) (y : Y) :
    (P.coinsLaw {c : P.Coins | P.output x y c ≠ f x y}).toReal =
      ∫ r, G P f x y r ∂P.shared.law := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (G_nonneg P f x y))
    (G_meas P f x y).aestronglyMeasurable]
  congr 1
  unfold Protocol.coinsLaw
  rw [Measure.prod_apply (Sw_meas P f x y)]
  refine lintegral_congr fun r => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  exact err_real P f x y r

end prot

end CZ_RERR

open CaiZhuInfo.Matrix CZ_RERR in
theorem solution {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) :
    ∃ (a : P.shared.Carrier → P.tree.Outcome → X → ℝ)
      (b : P.shared.Carrier → P.tree.Outcome → Z → Y → ℝ),
      (∀ r h x, 0 ≤ a r h x) ∧ (∀ r h z y, 0 ≤ b r h z y) ∧
      (∀ r x y, ∑ h, ∑ z, a r h x * b r h z y = 1) ∧
      (∀ r x y h, P.outcomeKernel r x y h = a r h x * ∑ z, b r h z y) ∧
      Integrable (fun r => ∑ x, ∑ y, mass μ (x, y) *
        ∑ h, ∑ z, (if z = f x y then 0 else a r h x * b r h z y)) P.shared.law ∧
      P.averageError μ f = ∫ r, ∑ x, ∑ y, mass μ (x, y) *
        ∑ h, ∑ z, (if z = f x y then 0 else a r h x * b r h z y) ∂P.shared.law := by
  have hGint : ∀ x y, Integrable (G P f x y) P.shared.law := fun x y =>
    (integrable_const (1 : ℝ)).mono' (G_meas P f x y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg P f x y r)]; exact G_le P f x y r)
  refine ⟨fun r h x => aF P r h x, fun r h z y => bF P r h z y,
    fun _ _ _ => ENNReal.toReal_nonneg, fun _ _ _ _ => ENNReal.toReal_nonneg,
    fun r x y => sum_one P x y r, fun r x y h => kernel_eq P x y r h, ?_, ?_⟩
  · show Integrable (fun r => ∑ x, ∑ y, mass μ (x, y) * G P f x y r) P.shared.law
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (hGint x y).const_mul _
  · show _ = ∫ r, ∑ x, ∑ y, mass μ (x, y) * G P f x y r ∂P.shared.law
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (hGint x y).const_mul _]
    simp_rw [integral_finsetSum _ fun y _ => (hGint _ y).const_mul _, integral_const_mul,
      ← coins_real P f]
    haveI : IsProbabilityMeasure P.coinsLaw := by unfold Protocol.coinsLaw; infer_instance
    have hS : {ω : P.Sample | P.outputVar ω ≠ f ω.1.1 ω.1.2} =
        ⋃ w ∈ (Finset.univ : Finset (X × Y)),
          ({w} : Set (X × Y)) ×ˢ {c | P.output w.1 w.2 c ≠ f w.1 w.2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_prod,
        Set.mem_singleton_iff, exists_true_left]
      exact ⟨fun h => ⟨ω.1, rfl, h⟩, fun ⟨w, hw, h⟩ => by subst hw; exact h⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (X × Y)))
        (fun w => ({w} : Set (X × Y)) ×ˢ {c : P.Coins | P.output w.1 w.2 c ≠ f w.1 w.2}) := by
      intro w _ w' _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      exact hne ((Set.mem_singleton_iff.1 h1).symm.trans (Set.mem_singleton_iff.1 h2))
    unfold Protocol.averageError
    rw [hS, Protocol.executionLaw, measure_biUnion_finset hdisj
      (fun w _ => (measurableSet_singleton w).prod (Sw_meas P f w.1 w.2))]
    simp only [Measure.prod_prod]
    rw [ENNReal.toReal_sum (fun w _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
