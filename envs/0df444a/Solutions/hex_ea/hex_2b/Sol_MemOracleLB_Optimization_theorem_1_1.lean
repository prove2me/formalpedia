-- Prove2me | solution 1 for MemOracleLB.Optimization.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:55:16.587869+00:00
-- url     : https://prove2.me/submissions/bf25134d-c24a-41b2-8e94-9bebc19ed818

import Mathlib
import Definitions.hex_92.hex_17.Def_MemOracleLB_Optimization_FixedRow
import Theorems.hex_12.hex_f9.Thm_MemOracleLB_Optimization_FixedRow_good_event
import Theorems.hex_24.hex_a2.Thm_MemOracleLB_Optimization_FixedRow_sep_query

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Pointwise

universe u



namespace MemOracleLB.Optimization.GLUE

open MemOracleLB.Optimization

variable {n : ℕ}

lemma rh_none_of_halt (act : List Bool → Sum (E n) ℝ) (O : E n → Bool) {t : ℕ} {h : List Bool}
    {z : ℝ} (ht : runHistory act O t = some h) (hz : act h = Sum.inr z) :
    ∀ j, t < j → runHistory act O j = none := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · simp [runHistory, ih hj]
    · subst hj; simp [runHistory, ht, hz]

lemma output_unique (act : List Bool → Sum (E n) ℝ) (O : E n → Bool) {t t' : ℕ}
    {h h' : List Bool} {z z' : ℝ} (ht : runHistory act O t = some h) (hz : act h = Sum.inr z)
    (ht' : runHistory act O t' = some h') (hz' : act h' = Sum.inr z') : z = z' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · rw [rh_none_of_halt act O ht hz t' hlt] at ht'; cases ht'
  · subst heq; rw [ht] at ht'; cases ht'; rw [hz] at hz'; cases hz'; rfl
  · rw [rh_none_of_halt act O ht' hz' t hgt] at ht; cases ht

lemma runs_agree (act : List Bool → Sum (E n) ℝ) (O O' : E n → Bool) (t : ℕ)
    (hag : ∀ k < t, ∀ q, queryAt act O k = some q → O q = O' q) :
    ∀ j ≤ t, runHistory act O j = runHistory act O' j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (by omega)
    simp only [runHistory]
    rw [← ih']
    rcases hr : runHistory act O j with _ | h
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rcases ha : act h with q | z
      · have : queryAt act O j = some q := by simp [queryAt, hr, ha]
        simp [hag j (by omega) q this]
      · rfl

lemma mem_oracle_iff (K : Set (E n)) (q : E n) : membershipOracle K q = true ↔ q ∈ K := by
  unfold membershipOracle; simp

lemma firstSep_le_queryCount {m : ℕ} (act : List Bool → Sum (E (m + 1)) ℝ)
    (A : Fin m → E (m + 1)) (L : ℝ) (hsub : scaledHardBody A L 1 ⊆ scaledHardBody A L 3)
    (V1 V3 : ℝ → Prop) (hdisj : ∀ z, V1 z → V3 z → False)
    (h1 : ∃ z, Outputs act (membershipOracle (scaledHardBody A L 1)) z ∧ V1 z)
    (h3 : ∃ z, Outputs act (membershipOracle (scaledHardBody A L 3)) z ∧ V3 z) :
    firstSep act A L ≤ queryCount act (membershipOracle (scaledHardBody A L 1)) := by
  unfold queryCount
  apply le_sInf
  rintro _ ⟨t, h, z, rfl, ht, hz⟩
  by_contra hlt
  push Not at hlt
  have hag : ∀ k < t, ∀ q, queryAt act (membershipOracle (scaledHardBody A L 1)) k = some q →
      membershipOracle (scaledHardBody A L 1) q = membershipOracle (scaledHardBody A L 3) q := by
    intro k hk q hq
    by_contra hne
    have hq1 : q ∉ scaledHardBody A L 1 := by
      intro hq1
      exact hne (by rw [(mem_oracle_iff _ q).2 hq1, (mem_oracle_iff _ q).2 (hsub hq1)])
    have hq3 : q ∈ scaledHardBody A L 3 := by
      rw [← mem_oracle_iff]
      have : membershipOracle (scaledHardBody A L 1) q = false := by
        cases hb : membershipOracle (scaledHardBody A L 1) q
        · rfl
        · exact absurd ((mem_oracle_iff _ q).1 hb) hq1
      rw [this] at hne
      simpa using (Ne.symm hne)
    have : firstSep act A L ≤ ((k + 1 : ℕ) : ℕ∞) := sInf_le ⟨k, q, rfl, hq, hq3, hq1⟩
    have : ((k + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast hk
    exact absurd hlt (not_lt.2 (by order))
  have hrun := runs_agree act _ _ t hag t le_rfl
  rw [ht] at hrun
  obtain ⟨z1, ⟨k1, h1', hk1, hz1⟩, hv1⟩ := h1
  obtain ⟨z3, ⟨k3, h3', hk3, hz3⟩, hv3⟩ := h3
  have e1 := output_unique act _ ht hz hk1 hz1
  have e3 := output_unique act _ hrun.symm hz hk3 hz3
  subst e1; subst e3
  exact hdisj _ hv1 hv3

end MemOracleLB.Optimization.GLUE



namespace MemOracleLB.Optimization.GLUE

open MemOracleLB.Optimization

lemma mem_hardBody_fixed {m : ℕ} (A : Fin m → E (m + 1)) (L b : ℝ) (x : E (m + 1)) :
    x ∈ hardBody (fixedRows A) L b ↔ (∀ i, |⟪A i, x⟫| ≤ 1) ∧ |⟪eLast m, x⟫| ≤ b * L := by
  simp [hardBody, fixedRows]

lemma norm_eLast (m : ℕ) : ‖eLast m‖ = 1 := by
  have : eLast m = EuclideanSpace.single (Fin.last m) (1 : ℝ) := rfl
  rw [this]; simp

lemma mul_sqrt_eq_rpow (x : ℝ) (hx : 0 < x) : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]

lemma convex_hardBody_fixed {m : ℕ} (A : Fin m → E (m + 1)) (L b : ℝ) :
    Convex ℝ (hardBody (fixedRows A) L b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_hardBody_fixed] at hx hy ⊢
  have key : ∀ (v : E (m + 1)) (B : ℝ), |⟪v, x⟫| ≤ B → |⟪v, y⟫| ≤ B → |⟪v, a • x + c • y⟫| ≤ B := by
    intro v B h1 h2
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc |a * ⟪v, x⟫ + c * ⟪v, y⟫| ≤ |a * ⟪v, x⟫| + |c * ⟪v, y⟫| := abs_add_le _ _
      _ = a * |⟪v, x⟫| + c * |⟪v, y⟫| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
      _ ≤ a * B + c * B := by gcongr
      _ = B := by rw [← add_mul, hac, one_mul]
  exact ⟨fun i => key _ _ (hx.1 i) (hy.1 i), key _ _ hx.2 hy.2⟩

lemma isClosed_hardBody_fixed {m : ℕ} (A : Fin m → E (m + 1)) (L b : ℝ) :
    IsClosed (hardBody (fixedRows A) L b) := by
  have : hardBody (fixedRows A) L b =
      (⋂ i, {x : E (m + 1) | |⟪A i, x⟫| ≤ 1}) ∩ {x | |⟪eLast m, x⟫| ≤ b * L} := by
    ext x; simp [mem_hardBody_fixed]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_le ?_ continuous_const)
    (isClosed_le ?_ continuous_const)
  · exact (continuous_const.inner continuous_id).abs
  · exact (continuous_const.inner continuous_id).abs

/-- Norm bound on the hard body under the good event. -/
lemma norm_le_of_good {m : ℕ} {C₀ ℓ b : ℝ} {A : Fin m → E (m + 1)} (hA : A ∈ goodSet C₀ m)
    (hC₀ : 0 ≤ C₀) (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ) {y : E (m + 1)}
    (hy : y ∈ hardBody (fixedRows A) (ℓ * (m + 1)) b) :
    ‖y‖ ≤ C₀ * (1 + b * ℓ) * (m + 1 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [mem_hardBody_fixed] at hy
  obtain ⟨_, s, _, _, _, hs2, hs3⟩ := hA
  have h1 := hs3 y hy.1
  have hpos : (0 : ℝ) < m + 1 := by positivity
  have hX := mul_sqrt_eq_rpow (m + 1) hpos
  calc ‖y‖ = ‖(y - ⟪eLast m, y⟫ • s) + ⟪eLast m, y⟫ • s‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - ⟪eLast m, y⟫ • s‖ + ‖⟪eLast m, y⟫ • s‖ := norm_add_le _ _
    _ = ‖y - ⟪eLast m, y⟫ • s‖ + |⟪eLast m, y⟫| * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C₀ * (m + 1 : ℝ) ^ (3 / 2 : ℝ) + (b * (ℓ * (m + 1))) * (C₀ * Real.sqrt (m + 1)) := by
        gcongr
        exact hy.2
    _ = C₀ * (1 + b * ℓ) * (m + 1 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← hX]; ring

lemma inClass_of_good {m : ℕ} {C₀ ℓ C b : ℝ} {A : Fin m → E (m + 1)} (hA : A ∈ goodSet C₀ m)
    (hC₀ : 0 ≤ C₀) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) (hℓ : 3 < ℓ)
    (hC : 2 * (1 + 3 * ℓ) * C₀ ≤ C) :
    InClass C (scaledHardBody A (ℓ * (m + 1)) b) := by
  have hpos : (0 : ℝ) < m + 1 := by positivity
  set L := ℓ * (m + 1) with hL
  have hLpos : 3 ≤ L := by rw [hL]; nlinarith
  have hball : Metric.closedBall (0 : E (m + 1)) 1 ⊆ scaledHardBody A L b := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨(2 : ℝ)⁻¹ • x, ?_, by simp [smul_smul]⟩
    rw [mem_hardBody_fixed]
    have hx2 : ‖(2 : ℝ)⁻¹ • x‖ ≤ 1 / 2 := by
      rw [norm_smul]; norm_num; linarith
    refine ⟨fun i => ?_, ?_⟩
    · calc |⟪A i, (2 : ℝ)⁻¹ • x⟫| ≤ ‖A i‖ * ‖(2 : ℝ)⁻¹ • x‖ := abs_real_inner_le_norm _ _
        _ ≤ 2 * (1 / 2) := by
            gcongr
            exact hA.1 i
        _ = 1 := by norm_num
    · calc |⟪eLast m, (2 : ℝ)⁻¹ • x⟫| ≤ ‖eLast m‖ * ‖(2 : ℝ)⁻¹ • x‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (1 / 2) := by rw [norm_eLast]; gcongr
        _ ≤ b * L := by nlinarith
  have hbdd : ∀ y ∈ scaledHardBody A L b, ‖y‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    have := norm_le_of_good hA hC₀ (by linarith) (by linarith) hy
    have hX : 0 ≤ (m + 1 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    push_cast
    rw [norm_smul, Real.norm_two]
    calc 2 * ‖y‖ ≤ 2 * (C₀ * (1 + b * ℓ) * (m + 1 : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
      _ = (2 * (C₀ * (1 + b * ℓ))) * (m + 1 : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ ≤ C * (m + 1 : ℝ) ^ (3 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hX
          have : b * ℓ ≤ 3 * ℓ := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this hC₀]
  have e : scaledHardBody A L b = (2 : ℝ) • hardBody (fixedRows A) L b := Set.image_smul
  refine ⟨⟨?_, ?_, ?_⟩, hball, fun y hy => ?_⟩
  · apply Metric.isCompact_of_isClosed_isBounded
    · rw [e]; exact (isClosed_hardBody_fixed A L b).smul₀ (2 : ℝ)
    · exact (Metric.isBounded_iff_subset_closedBall 0).2 ⟨_, fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hbdd y hy⟩
  · rw [e]; exact (convex_hardBody_fixed A L b).smul (2 : ℝ)
  · refine ⟨0, interior_mono hball ?_⟩
    rw [mem_interior]
    exact ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball, by simp⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hbdd y hy

lemma optimum_scaled {m : ℕ} {C₀ L b : ℝ} {A : Fin m → E (m + 1)} (hA : A ∈ goodSet C₀ m)
    (hb : 0 ≤ b) (hL : 0 ≤ L) :
    optimum (scaledHardBody A L b) (eLast m) = 2 * (b * L) := by
  obtain ⟨_, s, hs0, hs1, _⟩ := hA
  unfold optimum
  apply IsGreatest.csSup_eq
  refine ⟨⟨(2 : ℝ) • ((b * L) • s), ⟨(b * L) • s, ?_, rfl⟩, ?_⟩, ?_⟩
  · rw [mem_hardBody_fixed]
    refine ⟨fun i => ?_, ?_⟩
    · rw [inner_smul_right, hs0 i]; simp
    · rw [inner_smul_right, hs1, mul_one, abs_of_nonneg (by positivity)]
  · simp only [inner_smul_right, hs1]; ring
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_hardBody_fixed] at hy
    simp only [inner_smul_right]
    have := le_abs_self ⟪eLast m, y⟫
    linarith [hy.2]

lemma valid_disjoint {m : ℕ} {C₀ ℓ : ℝ} {A : Fin m → E (m + 1)} (hA : A ∈ goodSet C₀ m)
    (hℓ : 3 < ℓ) (z : ℝ)
    (h1 : ValidOutput (scaledHardBody A (ℓ * (m + 1)) 1) (eLast m) z)
    (h3 : ValidOutput (scaledHardBody A (ℓ * (m + 1)) 3) (eLast m) z) : False := by
  have hpos : (0 : ℝ) < m + 1 := by positivity
  have hL : 0 ≤ ℓ * (m + 1) := by positivity
  unfold ValidOutput at h1 h3
  rw [optimum_scaled hA (by norm_num) hL] at h1 h3
  push_cast at h1 h3
  rcases h1 with ⟨_, h1⟩
  rcases h3 with ⟨_, h3⟩
  have hz1 : z ≤ 2 * (1 * (ℓ * (m + 1))) := by rcases h1 with h | h <;> linarith [h.2]
  have hz3 : 2 * (3 * (ℓ * (m + 1))) / 2 ≤ z ∨ 2 * (3 * (ℓ * (m + 1))) - (m + 1) ≤ z := by
    rcases h3 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  rcases hz3 with h | h <;> nlinarith

end MemOracleLB.Optimization.GLUE



namespace MemOracleLB.Optimization.GLUE

lemma mem_oracle_iff' {n : ℕ} (K : Set (E n)) (q : E n) : membershipOracle K q = true ↔ q ∈ K := by
  unfold membershipOracle; simp

open MemOracleLB.Optimization

/-- All level sets of `f` are measurable. -/
def MeasPre {X β : Type*} [MeasurableSpace X] (f : X → β) : Prop := ∀ r, MeasurableSet {x | f x = r}

lemma measPre_const {X β : Type*} [MeasurableSpace X] (c : β) : MeasPre (fun _ : X => c) :=
  fun r => MeasurableSet.const (c = r)

lemma measPre_comp {X β γ : Type*} [MeasurableSpace X] [Countable β] {g : X → β}
    (hg : MeasPre g) {F : β → X → γ} (hF : ∀ b, MeasPre (F b)) : MeasPre (fun x => F (g x) x) := by
  intro r
  have : {x | F (g x) x = r} = ⋃ b, ({x | g x = b} ∩ {x | F b x = r}) := by
    ext x; simp
  rw [this]; exact MeasurableSet.iUnion fun b => (hg b).inter (hF b r)

lemma measPre_bool {X : Type*} [MeasurableSpace X] {g : X → Bool}
    (hg : MeasurableSet {x | g x = true}) : MeasPre g := by
  intro r; cases r
  · have : {x | g x = false} = {x | g x = true}ᶜ := by ext x; simp
    rw [this]; exact hg.compl
  · exact hg

lemma measPre_ite {X β : Type*} [MeasurableSpace X] {c : X → Bool}
    (hc : MeasurableSet {x | c x = true}) {f g : X → β} (hf : MeasPre f) (hg : MeasPre g) :
    MeasPre (fun x => if c x = true then f x else g x) := by
  intro r
  have : {x | (if c x = true then f x else g x) = r} =
      ({x | c x = true} ∩ {x | f x = r}) ∪ ({x | c x = true}ᶜ ∩ {x | g x = r}) := by
    ext x; by_cases h : c x = true <;> simp [h]
  rw [this]; exact (hc.inter (hf r)).union (hc.compl.inter (hg r))

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

lemma meas_isLeft {act : X → List Bool → Sum (E n) ℝ} (hact : ∀ h, Measurable fun x => act x h)
    (h : List Bool) : MeasurableSet {x | (act x h).isLeft = true} := by
  have : {x | (act x h).isLeft = true} = (fun x => act x h) ⁻¹' Set.range Sum.inl := by
    ext x; rcases hs : act x h with q | z <;> simp [hs]
  rw [this]; exact hact h measurableSet_range_inl

/-- The query extracted from an action (junk `0` on outputs). -/
def leftVal (s : Sum (E n) ℝ) : E n := Sum.elim id (fun _ => 0) s
def rightVal (s : Sum (E n) ℝ) : ℝ := Sum.elim (fun _ => 0) id s

lemma measurable_leftVal {act : X → List Bool → Sum (E n) ℝ}
    (hact : ∀ h, Measurable fun x => act x h) (h : List Bool) :
    Measurable fun x => leftVal (act x h) :=
  (measurable_id.sumElim measurable_const).comp (hact h)

lemma measurable_rightVal {act : X → List Bool → Sum (E n) ℝ}
    (hact : ∀ h, Measurable fun x => act x h) (h : List Bool) :
    Measurable fun x => rightVal (act x h) :=
  (measurable_const.sumElim measurable_id).comp (hact h)

lemma meas_runHistory {act : X → List Bool → Sum (E n) ℝ} (hact : ∀ h, Measurable fun x => act x h)
    {O : X → E n → Bool}
    (hO : ∀ Q : X → E n, Measurable Q → MeasurableSet {x | O x (Q x) = true}) :
    ∀ k, MeasPre (fun x => runHistory (act x) (O x) k) := by
  intro k
  induction k with
  | zero => exact measPre_const _
  | succ k ih =>
    let F : Option (List Bool) → X → Option (List Bool) := fun o x =>
      match o with
      | none => none
      | some h => if (act x h).isLeft = true then
          (fun b : Bool => some (h ++ [b])) (O x (leftVal (act x h))) else none
    have heq : (fun x => runHistory (act x) (O x) (k + 1)) =
        fun x => F (runHistory (act x) (O x) k) x := by
      funext x
      simp only [runHistory, F]
      rcases runHistory (act x) (O x) k with _ | h
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some]
        rcases act x h with q | z <;> simp [leftVal]
    rw [heq]
    apply measPre_comp ih
    rintro (_ | h)
    · exact measPre_const _
    · apply measPre_ite (meas_isLeft hact h) _ (measPre_const _)
      exact measPre_comp (F := fun b _ => some (h ++ [b])) (measPre_bool (hO _ (measurable_leftVal hact h)))
        (fun b => measPre_const _)

lemma meas_halt {act : X → List Bool → Sum (E n) ℝ} (hact : ∀ h, Measurable fun x => act x h)
    {O : X → E n → Bool}
    (hO : ∀ Q : X → E n, Measurable Q → MeasurableSet {x | O x (Q x) = true})
    (V : Set ℝ) (hV : MeasurableSet V) :
    MeasurableSet {x | ∃ z, Outputs (act x) (O x) z ∧ z ∈ V} := by
  have : {x | ∃ z, Outputs (act x) (O x) z ∧ z ∈ V} =
      ⋃ k : ℕ, ⋃ h : List Bool, ({x | runHistory (act x) (O x) k = some h} ∩
        ({x | (act x h).isLeft = true}ᶜ ∩ (fun x => rightVal (act x h)) ⁻¹' V)) := by
    ext x
    simp only [Outputs, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_preimage]
    constructor
    · rintro ⟨z, ⟨k, h, hk, hz⟩, hzV⟩
      exact ⟨k, h, hk, by simp [hz], by simpa [hz, rightVal] using hzV⟩
    · rintro ⟨k, h, hk, hl, hV⟩
      rcases ha : act x h with q | z
      · simp [ha] at hl
      · exact ⟨z, ⟨k, h, hk, ha⟩, by simpa [ha, rightVal] using hV⟩
  rw [this]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun h =>
    (meas_runHistory hact hO k _).inter ((meas_isLeft hact h).compl.inter
      (measurable_rightVal hact h hV))

lemma queryCount_gt_iff (act : List Bool → Sum (E n) ℝ) (O : E n → Bool) (T : ℕ) :
    (T : ℕ∞) < queryCount act O ↔
      ∀ t ≤ T, ∀ h, runHistory act O t = some h → (act h).isLeft = true := by
  constructor
  · intro hT t ht h hh
    by_contra hl
    rcases ha : act h with q | z
    · simp [ha] at hl
    · have : queryCount act O ≤ t := sInf_le ⟨t, h, z, rfl, hh, ha⟩
      have : (t : ℕ∞) ≤ T := by exact_mod_cast ht
      exact absurd hT (not_lt.2 (by order))
  · intro H
    unfold queryCount
    apply lt_of_lt_of_le (b := ((T + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self T)
    apply le_sInf
    rintro _ ⟨t, h, z, rfl, hh, ha⟩
    by_contra hlt
    push Not at hlt
    have : t ≤ T := by exact_mod_cast Order.le_of_lt_add_one (by exact_mod_cast hlt)
    have := H t this h hh
    simp [ha] at this

lemma meas_queryCount_gt {act : X → List Bool → Sum (E n) ℝ} (hact : ∀ h, Measurable fun x => act x h)
    {O : X → E n → Bool}
    (hO : ∀ Q : X → E n, Measurable Q → MeasurableSet {x | O x (Q x) = true}) (T : ℕ) :
    MeasurableSet {x | (T : ℕ∞) < queryCount (act x) (O x)} := by
  simp_rw [queryCount_gt_iff]
  have : {x | ∀ t ≤ T, ∀ h, runHistory (act x) (O x) t = some h → (act x h).isLeft = true} =
      ⋂ t ∈ Finset.range (T + 1), ⋂ h : List Bool,
        ({x | runHistory (act x) (O x) t = some h}ᶜ ∪ {x | (act x h).isLeft = true}) := by
    ext x; simp [or_iff_not_imp_left]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun t _ => MeasurableSet.iInter fun h =>
    (meas_runHistory hact hO t _).compl.union (meas_isLeft hact h)

end MemOracleLB.Optimization.GLUE



namespace MemOracleLB.Optimization.GLUE

open MemOracleLB.Optimization

lemma mem_scaled_iff {m : ℕ} (A : Fin m → E (m + 1)) (L b : ℝ) (q : E (m + 1)) :
    q ∈ scaledHardBody A L b ↔
      (∀ i, |⟪A i, (2 : ℝ)⁻¹ • q⟫| ≤ 1) ∧ |⟪eLast m, (2 : ℝ)⁻¹ • q⟫| ≤ b * L := by
  have : q ∈ scaledHardBody A L b ↔ (2 : ℝ)⁻¹ • q ∈ hardBody (fixedRows A) L b := by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [smul_smul] using hy
    · intro h; exact ⟨_, h, by simp [smul_smul]⟩
  rw [this]; simp [hardBody, fixedRows]

lemma meas_mem_scaled {m : ℕ} {Y : Type*} [MeasurableSpace Y] {Aof : Y → Fin m → E (m + 1)}
    (hA : Measurable Aof) {Q : Y → E (m + 1)} (hQ : Measurable Q) (L b : ℝ) :
    MeasurableSet {y | Q y ∈ scaledHardBody (Aof y) L b} := by
  have hQ2 : Measurable fun y => (2 : ℝ)⁻¹ • Q y := by fun_prop
  have : {y | Q y ∈ scaledHardBody (Aof y) L b} =
      (⋂ i, {y | |⟪Aof y i, (2 : ℝ)⁻¹ • Q y⟫| ≤ 1}) ∩ {y | |⟪eLast m, (2 : ℝ)⁻¹ • Q y⟫| ≤ b * L} := by
    ext y; simp [mem_scaled_iff]
  rw [this]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact ((measurable_pi_apply i).comp hA).inner hQ2 |>.abs
  · exact measurableSet_le ((measurable_const.inner hQ2).abs) measurable_const

lemma firstSep_le_iff {m : ℕ} (act : List Bool → Sum (E (m + 1)) ℝ) (A : Fin m → E (m + 1))
    (L : ℝ) (T : ℕ) :
    firstSep act A L ≤ (T : ℕ∞) ↔ ∃ k < T, ∃ h, runHistory act
      (membershipOracle (scaledHardBody A L 1)) k = some h ∧ (act h).isLeft = true ∧
        leftVal (act h) ∈ scaledHardBody A L 3 ∧ leftVal (act h) ∉ scaledHardBody A L 1 := by
  constructor
  · intro hT
    by_contra H
    push Not at H
    have : ((T + 1 : ℕ) : ℕ∞) ≤ firstSep act A L := by
      apply le_sInf
      rintro _ ⟨k, q, rfl, hq, h3, h1⟩
      by_contra hlt
      push Not at hlt
      have hk : k < T := Nat.lt_of_succ_lt_succ (by exact_mod_cast (show ((k + 1 : ℕ) : ℕ∞) < ((T + 1 : ℕ) : ℕ∞) from hlt))
      simp only [queryAt] at hq
      rcases hr : runHistory act (membershipOracle (scaledHardBody A L 1)) k with _ | h
      · simp [hr] at hq
      · rw [hr] at hq
        simp only [Option.bind_eq_bind, Option.bind_some] at hq
        rcases ha : act h with q' | z
        · rw [ha] at hq; cases hq
          exact H k hk h hr (by simp [ha]) (by simpa [ha, leftVal] using h3) |> fun h' =>
            h1 (by simpa [ha, leftVal] using h')
        · rw [ha] at hq; cases hq
    have h2 : (T : ℕ∞) < ((T + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self T
    exact absurd hT (not_le.2 (lt_of_lt_of_le h2 this))
  · rintro ⟨k, hk, h, hr, hl, h3, h1⟩
    rcases ha : act h with q | z
    · have hq : queryAt act (membershipOracle (scaledHardBody A L 1)) k = some q := by
        simp [queryAt, hr, ha]
      have : firstSep act A L ≤ ((k + 1 : ℕ) : ℕ∞) :=
        sInf_le ⟨k, q, rfl, hq, by simpa [ha, leftVal] using h3, by simpa [ha, leftVal] using h1⟩
      exact this.trans (by exact_mod_cast hk)
    · simp [ha] at hl

lemma meas_firstSep_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (act : Ω → List Bool → Sum (E (m + 1)) ℝ) (hact : ∀ h, Measurable fun ω => act ω h)
    (L : ℝ) (T : ℕ) :
    MeasurableSet {p : (Fin m → E (m + 1)) × Ω | firstSep (act p.2) p.1 L ≤ (T : ℕ∞)} := by
  simp_rw [firstSep_le_iff]
  have hact' : ∀ h, Measurable fun p : (Fin m → E (m + 1)) × Ω => act p.2 h :=
    fun h => (hact h).comp measurable_snd
  have hO : ∀ Q : (Fin m → E (m + 1)) × Ω → E (m + 1), Measurable Q →
      MeasurableSet {p | membershipOracle (scaledHardBody p.1 L 1) (Q p) = true} := by
    intro Q hQ
    simp_rw [mem_oracle_iff']
    exact meas_mem_scaled measurable_fst hQ L 1
  have : {p : (Fin m → E (m + 1)) × Ω | ∃ k < T, ∃ h, runHistory (act p.2)
      (membershipOracle (scaledHardBody p.1 L 1)) k = some h ∧ (act p.2 h).isLeft = true ∧
        leftVal (act p.2 h) ∈ scaledHardBody p.1 L 3 ∧
        leftVal (act p.2 h) ∉ scaledHardBody p.1 L 1} =
      ⋃ k ∈ Finset.range T, ⋃ h : List Bool,
        ({p | runHistory (act p.2) (membershipOracle (scaledHardBody p.1 L 1)) k = some h} ∩
          ({p | (act p.2 h).isLeft = true} ∩
            ({p | leftVal (act p.2 h) ∈ scaledHardBody p.1 L 3} ∩
              {p | leftVal (act p.2 h) ∈ scaledHardBody p.1 L 1}ᶜ))) := by
    ext p; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ => MeasurableSet.iUnion fun h =>
    (meas_runHistory hact' hO k _).inter ((meas_isLeft hact' h).inter
      ((meas_mem_scaled measurable_fst (measurable_leftVal hact' h) L 3).inter
        (meas_mem_scaled measurable_fst (measurable_leftVal hact' h) L 1).compl))

end MemOracleLB.Optimization.GLUE



namespace MemOracleLB.Optimization.GLUE

open MemOracleLB.Optimization

instance isProb_scaledGaussian (n : ℕ) : IsProbabilityMeasure (scaledGaussian n) := by
  unfold scaledGaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

instance isProb_rowLaw (m n : ℕ) : IsProbabilityMeasure (rowLaw m n) := by
  unfold rowLaw; infer_instance

lemma meas_valid {n : ℕ} (K : Set (E n)) (c : E n) : MeasurableSet {z : ℝ | ValidOutput K c z} := by
  unfold ValidOutput
  exact (measurableSet_lt measurable_const measurable_id).inter
    (((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)).union
     ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)))

lemma scaled_mono {m : ℕ} (A : Fin m → E (m + 1)) {L : ℝ} (hL : 0 ≤ L) :
    scaledHardBody A L 1 ⊆ scaledHardBody A L 3 := by
  apply Set.image_mono
  intro x hx
  rw [mem_hardBody_fixed] at hx ⊢
  exact ⟨hx.1, by linarith [hx.2]⟩

lemma ennreal_div_eq (a : ℕ) (b : ℕ) (hb : 0 < b) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) = ENNReal.ofReal ((a : ℝ) / b) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb)]; simp

lemma final_arith (β : ℝ≥0∞) (hβ : β ≤ (2 : ℝ≥0∞) ^ (-14 : ℤ))
    (h : ENNReal.ofReal (97 / 300) * (1 - β) ≤ 1 / 8 + 1024 * β) : False := by
  have e14 : (2 : ℝ≥0∞) ^ (-14 : ℤ) = (16384 : ℝ≥0∞)⁻¹ := by
    rw [show (-14 : ℤ) = -((14 : ℕ) : ℤ) by norm_num, ENNReal.zpow_neg, zpow_natCast]; norm_num
  rw [e14] at hβ
  have hβt : β ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hβ
  set b := β.toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbs : b ≤ 1 / 16384 := by
    have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (by norm_num)) hβ
    rw [ENNReal.toReal_inv] at this
    norm_num at this; linarith
  have e : β = ENNReal.ofReal b := (ENNReal.ofReal_toReal hβt).symm
  rw [e] at h
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal b = ENNReal.ofReal (1 - b) := by
    rw [ENNReal.ofReal_sub _ hb0, ENNReal.ofReal_one]
  have h2 : (1 / 8 : ℝ≥0∞) + 1024 * ENNReal.ofReal b = ENNReal.ofReal (1 / 8 + 1024 * b) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    congr 1
    · rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    · simp
  rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  nlinarith

theorem main : ∃ a C₀ : ℝ, 0 < a ∧ 1 ≤ C₀ ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ n : ℕ, N ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : OracleAlgorithm n Ω),
      (∀ (K : Set (E n)), InClass C K → ∀ c : E n, ‖c‖ = 1 →
        2 / 3 ≤ P {ω | Succeeds A K c ω}) →
      ∃ (K : Set (E n)) (c : E n), InClass C K ∧ ‖c‖ = 1 ∧
        1 / 100 ≤ P {ω | ENNReal.ofReal (a * (n : ℝ) ^ 2 / (Real.log n) ^ 2) ≤
          (queries A K c ω).toENNReal} ∧
        ENNReal.ofReal (a * (n : ℝ) ^ 2 / (Real.log n) ^ 2) ≤
          ∫⁻ ω, (queries A K c ω).toENNReal ∂P := by
  obtain ⟨C₀, hC₀2, N₂, hN₂, hK2⟩ := FixedRow.good_event
  obtain ⟨ℓ, c₀, hℓ, hc₀, N₁, hN₁, hK1⟩ := FixedRow.sep_query C₀ (by linarith)
  refine ⟨c₀ / 100, 2 * (1 + 3 * ℓ) * C₀, by positivity, by nlinarith, max N₁ N₂,
    le_max_of_le_left hN₁, ?_⟩
  intro C hC n hn Ω _ P _ Alg hsucc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : N₁ ≤ m + 1 := le_of_max_le_left hn
  have hm2 : N₂ ≤ m + 1 := le_of_max_le_right hn
  have hpos : (0 : ℝ) < m + 1 := by positivity
  set L : ℝ := ℓ * (m + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  set x : ℝ := c₀ * (m + 1 : ℝ) ^ 2 / (Real.log (m + 1)) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  set T : ℕ := ⌊x⌋₊ with hT
  have hxT : x < (T : ℝ) + 1 := Nat.lt_floor_add_one x
  let act : Ω → List Bool → Sum (E (m + 1)) ℝ := fun ω h => Alg.action (eLast m) h ω
  have hact : ∀ h, Measurable fun ω => act ω h := fun h => Alg.measurable_seed _ h
  set ρ := rowLaw m (m + 1) with hρ
  have hOK : ∀ K : Set (E (m + 1)), MeasurableSet K → ∀ Q : Ω → E (m + 1), Measurable Q →
      MeasurableSet {ω | membershipOracle K (Q ω) = true} := by
    intro K hK Q hQ
    simp_rw [mem_oracle_iff']
    exact hQ hK
  have hKmeas : ∀ A ∈ goodSet C₀ m, ∀ b : ℝ, 1 ≤ b → b ≤ 3 →
      InClass C (scaledHardBody A L b) ∧ MeasurableSet (scaledHardBody A L b) := by
    intro A hA b hb1 hb3
    have hI := inClass_of_good hA (by linarith) hb1 hb3 hℓ hC
    exact ⟨hI, hI.1.1.isClosed.measurableSet⟩
  -- the event of many queries
  let G : (Fin m → E (m + 1)) → Set Ω := fun A =>
    {ω | (T : ℕ∞) < queries Alg (scaledHardBody A L 1) (eLast m) ω}
  have hGmeas : ∀ A ∈ goodSet C₀ m, MeasurableSet (G A) := fun A hA =>
    meas_queryCount_gt hact (O := fun _ => membershipOracle (scaledHardBody A L 1))
      (hOK _ (hKmeas A hA 1 le_rfl (by norm_num)).2) T
  suffices H : ∃ A ∈ goodSet C₀ m, ENNReal.ofReal (1 / 100) ≤ P (G A) by
    obtain ⟨A, hA, hP⟩ := H
    have h100 : (1 / 100 : ℝ≥0∞) = ENNReal.ofReal (1 / 100) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    have hval : ENNReal.ofReal (c₀ / 100 * ((m + 1 : ℕ) : ℝ) ^ 2 / (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2)
        = ENNReal.ofReal x * ENNReal.ofReal (1 / 100) := by
      rw [← ENNReal.ofReal_mul hx0, hx]; push_cast; ring_nf
    have hxle : ENNReal.ofReal x ≤ ((T + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
    have hGq : ∀ ω ∈ G A, ((T + 1 : ℕ) : ℝ≥0∞) ≤
        (queries Alg (scaledHardBody A L 1) (eLast m) ω).toENNReal := by
      intro ω hω
      have : ((T + 1 : ℕ) : ℕ∞) ≤ queries Alg (scaledHardBody A L 1) (eLast m) ω :=
        Order.add_one_le_of_lt hω |>.trans' (by push_cast; rfl)
      simpa using ENat.toENNReal_le.2 this
    refine ⟨scaledHardBody A L 1, eLast m, (hKmeas A hA 1 le_rfl (by norm_num)).1,
      norm_eLast m, ?_, ?_⟩
    · rw [h100]
      refine hP.trans (measure_mono fun ω hω => ?_)
      rw [Set.mem_setOf_eq, hval]
      calc ENNReal.ofReal x * ENNReal.ofReal (1 / 100) ≤ ENNReal.ofReal x * 1 := by
            gcongr; rw [ENNReal.ofReal_le_one]; norm_num
        _ ≤ _ := by rw [mul_one]; exact hxle.trans (hGq ω hω)
    · rw [hval]
      calc ENNReal.ofReal x * ENNReal.ofReal (1 / 100)
          ≤ ((T + 1 : ℕ) : ℝ≥0∞) * P (G A) := by gcongr
        _ = ∫⁻ ω, (G A).indicator (fun _ => ((T + 1 : ℕ) : ℝ≥0∞)) ω ∂P := by
            rw [lintegral_indicator_const (hGmeas A hA)]
        _ ≤ _ := by
            apply lintegral_mono
            intro ω
            by_cases hω : ω ∈ G A
            · rw [Set.indicator_of_mem hω]; exact hGq ω hω
            · rw [Set.indicator_of_notMem hω]; exact bot_le
  let F : Set ((Fin m → E (m + 1)) × Ω) := {p | firstSep (act p.2) p.1 L ≤ (T : ℕ∞)}
  have hF : MeasurableSet F := meas_firstSep_le act hact L T
  have hgood : ∀ A ∈ goodSet C₀ m, P (G A) < ENNReal.ofReal (1 / 100) →
      ENNReal.ofReal (97 / 300) ≤ P {ω | firstSep (act ω) A L ≤ (T : ℕ∞)} := by
    intro A hA hG
    obtain ⟨hI1, hM1⟩ := hKmeas A hA 1 le_rfl (by norm_num)
    obtain ⟨hI3, hM3⟩ := hKmeas A hA 3 (by norm_num) le_rfl
    set S1 := {ω | Succeeds Alg (scaledHardBody A L 1) (eLast m) ω} with hS1def
    set S3 := {ω | Succeeds Alg (scaledHardBody A L 3) (eLast m) ω} with hS3def
    set Fs := {ω | firstSep (act ω) A L ≤ (T : ℕ∞)} with hFsdef
    have hS1 : MeasurableSet S1 :=
      meas_halt hact (O := fun _ => membershipOracle (scaledHardBody A L 1)) (hOK _ hM1) _
        (meas_valid _ _)
    have hS3 : MeasurableSet S3 :=
      meas_halt hact (O := fun _ => membershipOracle (scaledHardBody A L 3)) (hOK _ hM3) _
        (meas_valid _ _)
    have hP1 := hsucc _ hI1 (eLast m) (norm_eLast m)
    have hP3 := hsucc _ hI3 (eLast m) (norm_eLast m)
    have hsub : S1 ∩ S3 ⊆ G A ∪ Fs := by
      rintro ω ⟨h1, h3⟩
      by_cases hf : firstSep (act ω) A L ≤ (T : ℕ∞)
      · exact Or.inr hf
      · left
        have := firstSep_le_queryCount (act ω) A L (scaled_mono A hL0)
          (ValidOutput (scaledHardBody A L 1) (eLast m))
          (ValidOutput (scaledHardBody A L 3) (eLast m)) (valid_disjoint hA hℓ) h1 h3
        exact lt_of_lt_of_le (not_le.1 hf) this
    have r1 : (2 / 3 : ℝ) ≤ P.real S1 := by
      have := ENNReal.toReal_mono (measure_ne_top P S1) hP1
      rw [ENNReal.toReal_div] at this; simpa [Measure.real] using this
    have r3 : (2 / 3 : ℝ) ≤ P.real S3 := by
      have := ENNReal.toReal_mono (measure_ne_top P S3) hP3
      rw [ENNReal.toReal_div] at this; simpa [Measure.real] using this
    have hu := measureReal_union_add_inter (μ := P) (s := S1) hS3
    have hle : P.real (S1 ∪ S3) ≤ 1 := measureReal_le_one
    have rG : P.real (G A) < 1 / 100 := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hG
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    have hsr : P.real (S1 ∩ S3) ≤ P.real (G A) + P.real Fs :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  by_contra hcon
  push Not at hcon
  set Ms := toMeasurable ρ (goodSet C₀ m)ᶜ with hMs
  have hMm : MeasurableSet Ms := measurableSet_toMeasurable _ _
  have hMeq : ρ Ms = ρ (goodSet C₀ m)ᶜ := measure_toMeasurable _
  have hgoodM : ∀ A ∈ Msᶜ, A ∈ goodSet C₀ m := by
    intro A hA
    by_contra h
    exact hA (subset_toMeasurable ρ _ h)
  have hlow : ENNReal.ofReal (97 / 300) * ρ Msᶜ ≤ (ρ.prod P) F := by
    rw [Measure.prod_apply hF, ← lintegral_indicator_const hMm.compl]
    apply lintegral_mono
    intro A
    by_cases hA : A ∈ Msᶜ
    · rw [Set.indicator_of_mem hA]
      exact hgood A (hgoodM A hA) (hcon A (hgoodM A hA))
    · rw [Set.indicator_of_notMem hA]; exact bot_le
  have hup : (ρ.prod P) F ≤ 1 / 8 + 1024 * ρ (goodSet C₀ m)ᶜ := by
    rw [Measure.prod_apply_symm hF]
    calc ∫⁻ ω, ρ ((fun A => (A, ω)) ⁻¹' F) ∂P
        ≤ ∫⁻ _ω, (1 / 8 + 1024 * ρ (goodSet C₀ m)ᶜ) ∂P :=
          lintegral_mono fun ω => hK1 m hm1 (act ω)
      _ = 1 / 8 + 1024 * ρ (goodSet C₀ m)ᶜ := by simp
  rw [prob_compl_eq_one_sub hMm, hMeq] at hlow
  exact final_arith _ (hK2 m hm2) (hlow.trans hup)

end MemOracleLB.Optimization.GLUE


open MemOracleLB.Optimization in
theorem solution : ∃ a C₀ : ℝ, 0 < a ∧ 1 ≤ C₀ ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ C : ℝ, C₀ ≤ C → ∀ n : ℕ, N ≤ n →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : OracleAlgorithm n Ω),
      (∀ (K : Set (E n)), InClass C K → ∀ c : E n, ‖c‖ = 1 →
        2 / 3 ≤ P {ω | Succeeds A K c ω}) →
      ∃ (K : Set (E n)) (c : E n), InClass C K ∧ ‖c‖ = 1 ∧
        1 / 100 ≤ P {ω | ENNReal.ofReal (a * (n : ℝ) ^ 2 / (Real.log n) ^ 2) ≤
          (queries A K c ω).toENNReal} ∧
        ENNReal.ofReal (a * (n : ℝ) ^ 2 / (Real.log n) ^ 2) ≤
          ∫⁻ ω, (queries A K c ω).toENNReal ∂P :=
  MemOracleLB.Optimization.GLUE.main
