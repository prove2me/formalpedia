-- Prove2me | solution 1 for CaiZhuInfo.Matrix.mixture_protocol_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:08.672187+00:00
-- url     : https://prove2.me/submissions/52c961e5-fa4e-4cfa-bd79-9a651846568d

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel
import Theorems.hex_9f.hex_e9.Thm_CaiZhuInfo_Matrix_protocol_cost_formula

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_PROTO
open CaiZhuInfo.Matrix

def chainA : ℕ → CommunicationTree → CommunicationTree
  | 0, T => T
  | n + 1, T => .alice (chainA n T) (chainA n T)

def chainB : ℕ → CommunicationTree → CommunicationTree
  | 0, T => T
  | n + 1, T => .bob (chainB n T) (chainB n T)

def msgs (a : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, h => a h :: msgs a n (h ++ [a h])

theorem execute_chainA (T : CommunicationTree) (a b : List Bool → Bool) :
    ∀ (n : ℕ) (h : List Bool), (chainA n T).execute a b h = T.execute a b (h ++ msgs a n h) := by
  intro n
  induction n with
  | zero => intro h; simp [chainA, msgs]
  | succ n ih =>
    intro h
    simp only [chainA, CommunicationTree.execute, msgs]
    cases hah : a h <;> simp [ih]

theorem execute_chainB (T : CommunicationTree) (a b : List Bool → Bool) :
    ∀ (n : ℕ) (h : List Bool), (chainB n T).execute a b h = T.execute a b (h ++ msgs b n h) := by
  intro n
  induction n with
  | zero => intro h; simp [chainB, msgs]
  | succ n ih =>
    intro h
    simp only [chainB, CommunicationTree.execute, msgs]
    cases hbh : b h <;> simp [ih]

theorem msgs_eq : ∀ (n : ℕ) (a : List Bool → Bool) (A : ℕ → Bool) (h : List Bool),
    (∀ l : List Bool, a (h ++ l) = A l.length) → msgs a n h = List.ofFn (fun j : Fin n => A j) := by
  intro n
  induction n with
  | zero => intro a A h _; simp [msgs]
  | succ n ih =>
    intro a A h hA
    have h0 : a h = A 0 := by simpa using hA []
    rw [msgs, ih a (fun k => A (k + 1)) (h ++ [a h]), List.ofFn_succ, h0]
    · simp
    · intro l
      have := hA ([a h] ++ l)
      rw [← List.append_assoc] at this
      rw [this]; congr 1

def code (N : ℕ) (i : ℕ) : List Bool := List.ofFn (fun j : Fin N => decide (j.val = i))

theorem code_inj {N i i' : ℕ} (hi : i < N) (h : code N i = code N i') : i = i' := by
  unfold code at h
  have := congrFun (List.ofFn_inj.1 h) ⟨i, hi⟩
  simpa using this

theorem code_length (N i : ℕ) : (code N i).length = N := by simp [code]



theorem mass_indep {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (a : A) (b : B) :
    mass (independentLaw (uniformLaw A) (uniformLaw B)) (a, b) =
      (Fintype.card A : ℝ)⁻¹ * (Fintype.card B : ℝ)⁻¹ := by
  unfold mass independentLaw uniformLaw
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [ENNReal.toReal_mul]
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp
  · intro a' _ ha'
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha']
  · simp

theorem entropy_ite {H : Type} [Fintype H] (c : H) (d : ℝ) :
    FuchsVdGraaf.entropy (fun h => if c = h then d else 0) = -(d * Real.logb 2 d) := by
  unfold FuchsVdGraaf.entropy
  congr 1
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem entropy_inj {X H : Type} [Fintype X] [Fintype H] [Nonempty X] (o : X → H)
    (ho : Function.Injective o) :
    FuchsVdGraaf.entropy (fun h => ∑ x, (Fintype.card X : ℝ)⁻¹ * (if o x = h then 1 else 0)) =
      Real.logb 2 (Fintype.card X) := by
  unfold FuchsVdGraaf.entropy
  set c : ℝ := (Fintype.card X : ℝ)⁻¹
  have key : ∀ h, (∑ x, c * (if o x = h then (1:ℝ) else 0)) *
      Real.logb 2 (∑ x, c * (if o x = h then (1:ℝ) else 0)) =
      ∑ x, (if o x = h then c * Real.logb 2 c else 0) := by
    intro h
    by_cases hh : ∃ x0, o x0 = h
    · obtain ⟨x0, rfl⟩ := hh
      have e1 : ∑ x, c * (if o x = o x0 then (1:ℝ) else 0) = c := by
        rw [Finset.sum_eq_single x0]
        · simp
        · intro b _ hb; simp [ho.ne hb]
        · simp
      rw [e1, Finset.sum_eq_single x0]
      · simp
      · intro b _ hb; simp [ho.ne hb]
      · simp
    · push Not at hh
      simp [hh]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hN : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [c, Real.logb_inv]
  field_simp

theorem div_self_log (a : ℝ) : a / a * Real.logb 2 (a / a) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [div_self ha]

theorem fc_det {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] (μ : PMF (X × Y)) (o : X → H) :
    finiteCost μ (fun x _ h => if o x = h then (1:ℝ) else 0) =
      ∑ y, (∑ x, mass μ (x, y)) * FuchsVdGraaf.entropy
        (fun h => (∑ x, mass μ (x, y) * (if o x = h then (1:ℝ) else 0)) / ∑ x, mass μ (x, y)) := by
  unfold finiteCost
  have h2 : ∀ x, FuchsVdGraaf.entropy (fun h => (∑ y, mass μ (x, y) * (if o x = h then (1:ℝ) else 0)) /
      ∑ y, mass μ (x, y)) = 0 := by
    intro x
    have : (fun h => (∑ y, mass μ (x, y) * (if o x = h then (1:ℝ) else 0)) / ∑ y, mass μ (x, y)) =
        fun h => if o x = h then (∑ y, mass μ (x, y)) / ∑ y, mass μ (x, y) else 0 := by
      funext h; split_ifs <;> simp
    rw [this, entropy_ite, div_self_log, neg_zero]
  have h3 : ∀ x, FuchsVdGraaf.entropy (fun h => if o x = h then (1:ℝ) else 0) = 0 := by
    intro x; rw [entropy_ite]; simp
  simp only [h2, h3, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]


theorem fc_const {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] (μ : PMF (X × Y)) (o : X → H)
    (c : H) (ho : ∀ x, o x = c) :
    finiteCost μ (fun x _ h => if o x = h then (1:ℝ) else 0) = 0 := by
  rw [fc_det]
  apply Finset.sum_eq_zero
  intro y _
  have : (fun h => (∑ x, mass μ (x, y) * (if o x = h then (1:ℝ) else 0)) / ∑ x, mass μ (x, y)) =
      fun h => if c = h then (∑ x, mass μ (x, y)) / ∑ x, mass μ (x, y) else 0 := by
    funext h; simp only [ho]; split_ifs <;> simp
  rw [this, entropy_ite, div_self_log, neg_zero, mul_zero]

theorem fc_inj {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [Nonempty X] [Nonempty Y]
    (o : X → H) (ho : Function.Injective o) :
    finiteCost (independentLaw (uniformLaw X) (uniformLaw Y))
      (fun x _ h => if o x = h then (1:ℝ) else 0) = Real.logb 2 (Fintype.card X) := by
  rw [fc_det]
  simp only [mass_indep]
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : ∑ _x : X, (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ = (Fintype.card Y : ℝ)⁻¹ := by
    simp [Finset.card_univ]
  rw [hs]
  have hv : (fun h => (∑ x, (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
      (if o x = h then (1:ℝ) else 0)) / (Fintype.card Y : ℝ)⁻¹) =
      fun h => ∑ x, (Fintype.card X : ℝ)⁻¹ * (if o x = h then 1 else 0) := by
    funext h
    rw [Finset.sum_div]
    congr 1; funext x
    field_simp
  rw [hv, entropy_inj o ho]
  simp [Finset.card_univ]

theorem execute_eq_msgs (T : CommunicationTree) :
    ∀ (a b : List Bool → Bool) (h : List Bool),
      T.execute a b h = h ++ T.outcomeMessages (T.executeOutcome a b h) := by
  induction T with
  | leaf => intro a b h; simp [CommunicationTree.execute, CommunicationTree.outcomeMessages]
  | alice zero one ih0 ih1 =>
    intro a b h
    simp only [CommunicationTree.execute, CommunicationTree.executeOutcome]
    cases a h <;> simp [ih0, ih1, CommunicationTree.outcomeMessages]
  | bob zero one ih0 ih1 =>
    intro a b h
    simp only [CommunicationTree.execute, CommunicationTree.executeOutcome]
    cases b h <;> simp [ih0, ih1, CommunicationTree.outcomeMessages]

theorem card_mat {F : Type} [Fintype F] (a b : ℕ) :
    Fintype.card (Mat F a b) = Fintype.card F ^ (a * b) := by
  rw [show Fintype.card (Mat F a b) = Fintype.card (Fin a → Fin b → F) from
    Fintype.card_congr (Equiv.refl _)]
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

instance mscM {F : Type} (a b : ℕ) : MeasurableSingletonClass (Mat F a b) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

noncomputable abbrev trivSource : RandomSource := ⟨Unit, inferInstance, Measure.dirac (), inferInstance⟩

noncomputable def sharedPMF {F : Type} [Field F] [Fintype F] (t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1) :
    PMF (Bool × Mat F t s) :=
  PMF.ofFintype (fun r => (if r.1 then α else 1 - α) * (Fintype.card (Mat F t s) : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hN : (Fintype.card (Mat F t s) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_left_comm, ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _), mul_one,
      mul_left_comm, ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _), mul_one,
      add_tsub_cancel_of_le hα])

noncomputable abbrev sharedSource {F : Type} [Field F] [Fintype F] (t s : ℕ) (α : ℝ≥0∞)
    (hα : α ≤ 1) : RandomSource :=
  ⟨Bool × Mat F t s, inferInstance, (sharedPMF (F := F) t s α hα).toMeasure, inferInstance⟩

noncomputable def decX {F : Type} [Field F] [Fintype F] (t m : ℕ) (l : List Bool) : Mat F t m :=
  if hx : ∃ x : Mat F t m, code (Fintype.card (Mat F t m)) (Fintype.equivFin _ x).val = l
  then Classical.choose hx else 0

noncomputable abbrev mixP {F : Type} [Field F] [Fintype F] (m t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1) :
    Protocol (Mat F t m) (Mat F s m) (Mat F t s) :=
  { shared := sharedSource (F := F) t s α hα
    privateA := trivSource
    privateB := trivSource
    tree := chainA (Fintype.card (Mat F t m)) .leaf
    sendA := fun x r _ h => r.1 && decide (h.length = (Fintype.equivFin _ x).val)
    sendB := fun _ _ _ _ => false
    out := fun y r _ h => if r.1 then matrixProduct (decX t m h) y else r.2
    sendA_measurable := fun _ _ => measurable_of_countable _
    sendB_measurable := fun _ _ => measurable_const
    out_measurable := fun _ _ => @measurable_of_countable _ _ _ ⊤ _ _ _ }

end CZ_PROTO

namespace CZ_PROTO
open CaiZhuInfo.Matrix

noncomputable def outc {F : Type} [Field F] [Fintype F] (t m : ℕ) (b : Bool) (x : Mat F t m) :
    (chainA (Fintype.card (Mat F t m)) .leaf).Outcome :=
  (chainA (Fintype.card (Mat F t m)) .leaf).executeOutcome
    (fun l => b && decide (l.length = (Fintype.equivFin _ x).val)) (fun _ => false) []

theorem exec_mix {F : Type} [Field F] [Fintype F] (t m : ℕ) (b : Bool) (x : Mat F t m)
    (bf : List Bool → Bool) :
    (chainA (Fintype.card (Mat F t m)) .leaf).execute
      (fun l => b && decide (l.length = (Fintype.equivFin _ x).val)) bf [] =
      List.ofFn (fun j : Fin (Fintype.card (Mat F t m)) =>
        b && decide (j.val = (Fintype.equivFin _ x).val)) := by
  rw [execute_chainA]
  simp only [CommunicationTree.execute, List.nil_append]
  exact msgs_eq _ _ (fun k => b && decide (k = (Fintype.equivFin _ x).val)) _ (by intro l; simp)

theorem outc_inj {F : Type} [Field F] [Fintype F] (t m : ℕ) :
    Function.Injective (outc (F := F) t m true) := by
  intro x x' h
  have e := exec_mix (F := F) t m true x (fun _ => false)
  have e' := exec_mix (F := F) t m true x' (fun _ => false)
  rw [execute_eq_msgs] at e e'
  unfold outc at h
  rw [h] at e
  rw [e] at e'
  simp only [Bool.true_and] at e'
  have := code_inj (Fintype.equivFin _ x).isLt e'
  exact (Fintype.equivFin _).injective (Fin.ext this)

theorem outc_const {F : Type} [Field F] [Fintype F] (t m : ℕ) (x : Mat F t m) :
    outc (F := F) t m false x = outc t m false 0 := by
  unfold outc
  simp only [Bool.false_and]

theorem mix_kernel {F : Type} [Field F] [Fintype F] (m t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1)
    (r : Bool × Mat F t s) (x : Mat F t m) (y : Mat F s m) (h) :
    (mixP m t s α hα).outcomeKernel r x y h = if outc t m r.1 x = h then 1 else 0 := by
  unfold Protocol.outcomeKernel
  show ((((Measure.dirac ()).prod (Measure.dirac ()) : Measure (Unit × Unit)))
    {e | outc t m r.1 x = h}).toReal = _
  split_ifs with hh
  · have hset : {e : Unit × Unit | outc t m r.1 x = h} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => hh)
    rw [hset, measure_univ, ENNReal.toReal_one]
  · simp [hh]

theorem mix_hist {F : Type} [Field F] [Fintype F] (m t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1)
    (x : Mat F t m) (y : Mat F s m) (c : (mixP m t s α hα).Coins) :
    (mixP m t s α hα).history x y c = List.ofFn (fun j : Fin (Fintype.card (Mat F t m)) =>
        c.1.1 && decide (j.val = (Fintype.equivFin _ x).val)) :=
  exec_mix t m c.1.1 x _

theorem mix_output {F : Type} [Field F] [Fintype F] (m t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1)
    (x : Mat F t m) (y : Mat F s m) (c : (mixP m t s α hα).Coins) :
    (mixP m t s α hα).output x y c = if c.1.1 then matrixProduct x y else c.1.2 := by
  unfold Protocol.output
  rw [mix_hist]
  show (if c.1.1 then matrixProduct (decX t m _) y else c.1.2) = _
  cases hc : c.1.1
  · simp
  · simp only [if_true, Bool.true_and]
    congr 1
    have hx : ∃ x' : Mat F t m, code (Fintype.card (Mat F t m)) (Fintype.equivFin _ x').val =
        code (Fintype.card (Mat F t m)) (Fintype.equivFin _ x).val := ⟨x, rfl⟩
    unfold decX
    rw [show (List.ofFn fun j : Fin (Fintype.card (Mat F t m)) =>
      decide (↑j = ((Fintype.equivFin (Mat F t m)) x).val)) =
      code (Fintype.card (Mat F t m)) (Fintype.equivFin _ x).val from rfl]
    rw [dif_pos hx]
    have := code_inj (Fintype.equivFin _ _).isLt (Classical.choose_spec hx)
    exact (Fintype.equivFin _).injective (Fin.ext this)

end CZ_PROTO

namespace CZ_PROTO
open CaiZhuInfo.Matrix

theorem pmf_toReal {F : Type} [Field F] [Fintype F] (t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1)
    (r : Bool × Mat F t s) :
    ((sharedPMF (F := F) t s α hα) r).toReal =
      (if r.1 then α.toReal else (1 - α).toReal) * (Fintype.card (Mat F t s) : ℝ)⁻¹ := by
  unfold sharedPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  split_ifs <;> rfl

theorem mix_cost {F : Type} [Field F] [Fintype F] (m t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1) :
    (mixP m t s α hα).informationCost (matrixPrior F t s m) =
      α.toReal * Real.logb 2 (Fintype.card (Mat F t m)) := by
  obtain ⟨_, hc⟩ := protocol_cost_formula (mixP (F := F) m t s α hα) (matrixPrior F t s m)
  rw [hc]
  show ∫ r : Bool × Mat F t s, finiteCost (matrixPrior F t s m)
      (fun x y h => (mixP (F := F) m t s α hα).outcomeKernel r x y h)
      ∂(sharedPMF (F := F) t s α hα).toMeasure = _
  have hg : ∀ r : Bool × Mat F t s, finiteCost (matrixPrior F t s m)
      (fun x y h => (mixP (F := F) m t s α hα).outcomeKernel r x y h) =
      if r.1 then Real.logb 2 (Fintype.card (Mat F t m)) else 0 := by
    intro r
    simp only [mix_kernel]
    cases r.1
    · simp only [Bool.false_eq_true, if_false]
      exact fc_const _ _ (outc t m false 0) (outc_const t m)
    · exact fc_inj _ (outc_inj t m)
  rw [show (fun r => finiteCost (matrixPrior F t s m)
      (fun x y h => (mixP (F := F) m t s α hα).outcomeKernel r x y h)) =
      fun r : Bool × Mat F t s => if r.1 then Real.logb 2 (Fintype.card (Mat F t m)) else 0
    from funext hg]
  rw [integral_fintype (Integrable.of_finite)]
  have hs : ∀ r : Bool × Mat F t s, (sharedPMF (F := F) t s α hα).toMeasure.real {r} =
      (if r.1 then α.toReal else (1 - α).toReal) * (Fintype.card (Mat F t s) : ℝ)⁻¹ := by
    intro r
    rw [← pmf_toReal]
    show ((sharedPMF (F := F) t s α hα).toMeasure {r}).toReal = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r)]
  simp only [hs]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, smul_zero,
    Finset.sum_const_zero, add_zero, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hN : (Fintype.card (Mat F t s) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

theorem mix_err {F : Type} [Field F] [Fintype F] (m t s : ℕ) (α : ℝ≥0∞) (hα : α ≤ 1)
    (x : Mat F t m) (y : Mat F s m) :
    (mixP m t s α hα).pointwiseError matrixProduct x y =
      (1 - α).toReal * (1 - (Fintype.card (Mat F t s) : ℝ)⁻¹) := by
  unfold Protocol.pointwiseError
  have hset : {c : (mixP (F := F) m t s α hα).Coins |
      (mixP (F := F) m t s α hα).output x y c ≠ matrixProduct x y} =
      {r : Bool × Mat F t s | r.1 = false ∧ r.2 ≠ matrixProduct x y} ×ˢ Set.univ := by
    ext c
    show (mixP (F := F) m t s α hα).output x y c ≠ matrixProduct x y ↔
      (c.1.1 = false ∧ c.1.2 ≠ matrixProduct x y) ∧ True
    rw [mix_output, and_true]
    cases c.1.1 <;> simp
  rw [hset]
  show (((sharedPMF (F := F) t s α hα).toMeasure.prod _) _).toReal = _
  rw [Measure.prod_prod, measure_univ, mul_one, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun r _ => by
      unfold Set.indicator; split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
  have hi : ∀ r : Bool × Mat F t s,
      (Set.indicator {r : Bool × Mat F t s | r.1 = false ∧ r.2 ≠ matrixProduct x y}
        (sharedPMF (F := F) t s α hα) r).toReal =
      if r.1 = false ∧ r.2 ≠ matrixProduct x y then
        (if r.1 then α.toReal else (1 - α).toReal) * (Fintype.card (Mat F t s) : ℝ)⁻¹ else 0 := by
    intro r
    by_cases hr : r.1 = false ∧ r.2 ≠ matrixProduct x y
    · rw [Set.indicator_of_mem (show r ∈ {r : Bool × Mat F t s | r.1 = false ∧
          r.2 ≠ matrixProduct x y} from hr), if_pos hr]
      exact pmf_toReal t s α hα r
    · rw [Set.indicator_of_notMem (show r ∉ {r : Bool × Mat F t s | r.1 = false ∧
          r.2 ≠ matrixProduct x y} from hr), if_neg hr]
      rfl
  simp only [hi]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.true_eq_false, false_and, if_false, Finset.sum_const_zero,
    zero_add, true_and, Bool.false_eq_true]
  have hsplit : ∀ M : Mat F t s, (if M ≠ matrixProduct x y then
      (1 - α).toReal * (Fintype.card (Mat F t s) : ℝ)⁻¹ else 0) =
      (1 - α).toReal * (Fintype.card (Mat F t s) : ℝ)⁻¹ -
      if matrixProduct x y = M then (1 - α).toReal * (Fintype.card (Mat F t s) : ℝ)⁻¹ else 0 := by
    intro M
    by_cases hM : M = matrixProduct x y
    · subst hM; simp
    · simp [hM, Ne.symm hM]
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (Mat F t s) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end CZ_PROTO

open CZ_PROTO CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hs : 0 < s) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∃ P : Protocol (Mat F t m) (Mat F s m) (Mat F t s),
      (∀ x y, P.pointwiseError matrixProduct x y ≤ ε) ∧
      P.informationCost (matrixPrior F t s m) ≤
        alpha F t s ε * (m : ℝ) * t * logTwo (Fintype.card F) := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  set Q : ℝ := (Fintype.card F : ℝ) ^ (t * s) with hQdef
  have hQ : 1 < Q := one_lt_pow₀ hq (Nat.mul_ne_zero (by omega) (by omega))
  have hcQ : 0 ≤ Q / (Q - 1) := div_nonneg (by linarith) (by linarith)
  have ha0 : 0 ≤ alpha F t s ε := le_max_right _ _
  have ha1 : alpha F t s ε ≤ 1 := by
    unfold alpha
    exact max_le (by nlinarith) zero_le_one
  have hA : ENNReal.ofReal (alpha F t s ε) ≤ 1 := ENNReal.ofReal_le_one.2 ha1
  refine ⟨mixP m t s (ENNReal.ofReal (alpha F t s ε)) hA, ?_, ?_⟩
  · intro x y
    rw [mix_err, ENNReal.toReal_sub_of_le hA ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal ha0, card_mat, Nat.cast_pow]
    rw [← hQdef]
    have hQ0 : Q ≠ 0 := by linarith
    have hQ1 : Q - 1 ≠ 0 := by linarith
    unfold alpha
    rcases le_total 0 (1 - (Fintype.card F : ℝ) ^ (t * s) /
        ((Fintype.card F : ℝ) ^ (t * s) - 1) * ε) with hpos | hneg
    · rw [max_eq_left hpos, ← hQdef]
      apply le_of_eq
      field_simp
      ring
    · rw [max_eq_right hneg]
      rw [← hQdef] at hneg
      have h1 : 1 ≤ Q / (Q - 1) * ε := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
      have h2 : (1 - 0) * (1 - Q⁻¹) = (Q - 1) / Q := by field_simp; ring
      rw [h2, div_le_iff₀ (by linarith)]
      linarith
  · rw [mix_cost, ENNReal.toReal_ofReal ha0, card_mat, Nat.cast_pow, Real.logb_pow]
    unfold logTwo
    apply le_of_eq
    push_cast
    ring
