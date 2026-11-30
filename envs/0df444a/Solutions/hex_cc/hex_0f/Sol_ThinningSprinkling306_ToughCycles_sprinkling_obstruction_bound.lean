-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.sprinkling_obstruction_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:22.507599+00:00
-- url     : https://prove2.me/submissions/d5182fd2-9845-42dd-992e-fc84fa75ef23

import Theorems.hex_c2.hex_bc.Thm_ThinningSprinkling306_ToughCycles_sprinkling_short_connections
import Theorems.hex_cf.hex_f5.Thm_ThinningSprinkling306_ToughCycles_final_sprinkling
import Theorems.hex_98.hex_23.Thm_ThinningSprinkling306_ToughCycles_Aux_independentProbability_eq_sum
import Theorems.hex_70.hex_75.Thm_ThinningSprinkling306_ToughCycles_Aux_sampleProbability_eq_sum

open Filter
open ThinningSprinkling306.ToughCycles

namespace L42

noncomputable def bern (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

lemma bern_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ bern q b := by
  cases b <;> simp [bern] <;> linarith

lemma bern_sum (q : ℝ) : ∑ b : Bool, bern q b = 1 := by
  simp [bern]

noncomputable def PV {n : ℕ} {T : Type} [Fintype T] (μ : T → ℝ) (g : (Fin n → T) → ℝ) : ℝ :=
  ∑ ω : Fin n → T, (∏ v, μ (ω v)) * g ω

noncomputable def pushW {T T' : Type} [Fintype T] [DecidableEq T'] (φ : T → T') (μ : T → ℝ)
    (s : T') : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => φ x = s), μ x

lemma push {n : ℕ} {T T' : Type} [Fintype T] [Fintype T'] [DecidableEq T'] (φ : T → T')
    (μ : T → ℝ) (g : (Fin n → T') → ℝ) :
    PV μ (fun ω => g (φ ∘ ω)) = PV (n := n) (pushW φ μ) g := by
  classical
  unfold PV pushW
  rw [← Finset.sum_fiberwise Finset.univ (fun ω : Fin n → T => φ ∘ ω)]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  have hset : (Finset.univ.filter fun ω : Fin n → T => φ ∘ ω = ω') =
      Fintype.piFinset (fun v => Finset.univ.filter fun x => φ x = ω' v) := by
    ext ω
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : φ ∘ ω = ω' := by
    funext v
    have := (Fintype.mem_piFinset.1 hω) v
    simpa using this
  simp only [this]

lemma pushW_total {T T' : Type} [Fintype T] [Fintype T'] [DecidableEq T'] (φ : T → T')
    (μ : T → ℝ) : ∑ s, pushW φ μ s = ∑ x, μ x := by
  unfold pushW
  exact Finset.sum_fiberwise Finset.univ φ μ

/-- encoding of finsets as indicator functions -/
def dec1 {n : ℕ} (β : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun v => β v = true

def dec1E {n : ℕ} : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := dec1
  invFun S v := decide (v ∈ S)
  left_inv β := by funext v; simp [dec1]
  right_inv S := by ext v; simp [dec1]

def decE {n r : ℕ} : (Fin n → Fin r → Bool) ≃ (Fin r → Finset (Fin n)) where
  toFun ω i := Finset.univ.filter fun v => ω v i = true
  invFun U v i := decide (v ∈ U i)
  left_inv ω := by funext v i; simp
  right_inv U := by funext i; ext v; simp

lemma prod_bern {n : ℕ} (a : ℝ) (S : Finset (Fin n)) :
    ∏ v, bern a (decide (v ∈ S)) = a ^ S.card * (1 - a) ^ (n - S.card) := by
  classical
  have : ∀ v, bern a (decide (v ∈ S)) = if v ∈ S then a else 1 - a := by
    intro v; by_cases h : v ∈ S <;> simp [bern, h]
  simp only [this]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff]
    simp

open Classical in
lemma IND {n r : ℕ} (c : Fin r → ℝ) (E : (Fin r → Finset (Fin n)) → Prop) :
    ∑ U ∈ Finset.univ.filter E, ∏ i, (c i ^ (U i).card * (1 - c i) ^ (n - (U i).card)) =
      ∑ ω : Fin n → Fin r → Bool, (∏ v, ∏ i, bern (c i) (ω v i)) *
        (if E (decE ω) then 1 else 0) := by
  rw [Finset.sum_filter]
  rw [← Fintype.sum_equiv decE (fun ω => if E (decE ω) then
      ∏ i, (c i ^ (decE ω i).card * (1 - c i) ^ (n - (decE ω i).card)) else 0)
      (fun U => if E U then ∏ i, (c i ^ (U i).card * (1 - c i) ^ (n - (U i).card)) else 0)
      (fun _ => rfl)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · rw [mul_one, Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← prod_bern]
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    simp [decE]
  · simp

open Classical in
lemma SAMP {n : ℕ} (a : ℝ) (E : Finset (Fin n) → Prop) :
    ∑ S ∈ Finset.univ.filter E, a ^ S.card * (1 - a) ^ (n - S.card) =
      ∑ β : Fin n → Bool, (∏ v, bern a (β v)) * (if E (dec1 β) then 1 else 0) := by
  rw [Finset.sum_filter]
  rw [← Fintype.sum_equiv dec1E (fun β => if E (dec1 β) then
      a ^ (dec1 β).card * (1 - a) ^ (n - (dec1 β).card) else 0)
      (fun S => if E S then a ^ S.card * (1 - a) ^ (n - S.card) else 0) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs with h
  · rw [mul_one, ← prod_bern]
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    simp [dec1]
  · simp

lemma total_r {n r : ℕ} (c : Fin r → ℝ) :
    ∑ ω : Fin n → Fin r → Bool, (∏ v, ∏ i, bern (c i) (ω v i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin r → Bool) => ∏ i, bern (c i) (b i))]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [← Fintype.prod_sum (fun (i : Fin r) (b : Bool) => bern (c i) b)]
  exact Finset.prod_eq_one fun i _ => bern_sum _

lemma total_1 {n : ℕ} (a : ℝ) :
    ∑ β : Fin n → Bool, (∏ v, bern a (β v)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bern a b)]
  exact Finset.prod_eq_one fun v _ => bern_sum _

end L42


namespace L42

lemma mem_component {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ ∃ (hv : v ∈ W) (hu : u ∈ W),
      (G.induce (W : Set (Fin n))).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  unfold component
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hv, hu, h⟩; exact ⟨hu, hv, hu, h⟩

lemma self_mem_component {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ W) : v ∈ component G W v :=
  mem_component.2 ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

lemma component_eq {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {v u : Fin n}
    (h : u ∈ component G W v) : component G W u = component G W v := by
  obtain ⟨hv, hu, hr⟩ := mem_component.1 h
  ext x
  rw [mem_component, mem_component]
  constructor
  · rintro ⟨_, hx, hux⟩; exact ⟨hv, hx, hr.trans hux⟩
  · rintro ⟨_, hx, hvx⟩; exact ⟨hu, hx, hr.symm.trans hvx⟩

lemma component_mono {n : ℕ} {G : SimpleGraph (Fin n)} {W W' : Finset (Fin n)} {v u : Fin n}
    (hW : W ⊆ W') (h : u ∈ component G W v) : u ∈ component G W' v := by
  obtain ⟨hv, hu, hr⟩ := mem_component.1 h
  refine mem_component.2 ⟨hW hv, hW hu, ?_⟩
  have hle : (W : Set (Fin n)) ≤ (W' : Set (Fin n)) := by
    intro x hx; exact hW hx
  exact hr.map (G.induceHomOfLE hle).toHom

lemma seeded_antitone {n : ℕ} (G : SimpleGraph (Fin n)) {A W W' : Finset (Fin n)}
    (hA : A ⊆ W) (hW : W ⊆ W') :
    (seededComponents G W' A).card ≤ (seededComponents G W A).card := by
  classical
  let f : Finset (Fin n) → Finset (Fin n) := fun C =>
    if h : (C ∩ A).Nonempty then component G W' h.choose else ∅
  have hsub : seededComponents G W' A ⊆ (seededComponents G W A).image f := by
    intro C' hC'
    unfold seededComponents components at hC'
    rw [Finset.mem_filter, Finset.mem_image] at hC'
    obtain ⟨⟨u, huW, rfl⟩, a, ha⟩ := hC'
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_image]
    refine ⟨component G W a, ?_, ?_⟩
    · unfold seededComponents components
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨a, hA ha.2, rfl⟩, a, Finset.mem_inter.2 ⟨self_mem_component (hA ha.2), ha.2⟩⟩
    · have hne : (component G W a ∩ A).Nonempty :=
        ⟨a, Finset.mem_inter.2 ⟨self_mem_component (hA ha.2), ha.2⟩⟩
      simp only [f, dif_pos hne]
      have h1 := (Finset.mem_inter.1 hne.choose_spec).1
      have h2 := component_mono hW h1
      rw [component_eq h2, component_eq ha.1]
  calc (seededComponents G W' A).card ≤ ((seededComponents G W A).image f).card :=
        Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

lemma seeded_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (W A : Finset (Fin n)) :
    (seededComponents G W A).card ≤ n := by
  classical
  calc (seededComponents G W A).card ≤ (components G W).card := by
        unfold seededComponents; exact Finset.card_filter_le _ _
    _ ≤ W.card := by unfold components; exact Finset.card_image_le
    _ ≤ n := by simpa using Finset.card_le_univ W

end L42


namespace L42

lemma PV_mono {n : ℕ} {T : Type} [Fintype T] (μ : T → ℝ) (hμ : ∀ t, 0 ≤ μ t)
    (g g' : (Fin n → T) → ℝ) (h : ∀ ω, g ω ≤ g' ω) : PV μ g ≤ PV μ g' := by
  unfold PV
  refine Finset.sum_le_sum fun ω _ => ?_
  exact mul_le_mul_of_nonneg_left (h ω) (Finset.prod_nonneg fun v _ => hμ _)

lemma PV_congr_w {n : ℕ} {T : Type} [Fintype T] (μ μ' : T → ℝ) (h : ∀ t, μ t = μ' t)
    (g : (Fin n → T) → ℝ) : PV μ g = PV μ' g := by
  have : μ = μ' := funext h
  rw [this]

/-- abstract comparison of two laws on the three states out(0) / W-only(1) / A(2) -/
lemma compare {n : ℕ} (μN μS : Fin 3 → ℝ) (hS : ∀ s, 0 ≤ μS s) (hN0 : 0 ≤ μN 0)
    (h0 : μN 0 ≤ μS 0) (hpos : 0 < μS 0) (h2 : μN 2 = μS 2)
    (htot : μN 0 + μN 1 + μN 2 = μS 0 + μS 1 + μS 2)
    (g : (Fin n → Fin 3) → ℝ)
    (hg : ∀ σ σ' : Fin n → Fin 3, (∀ v, σ v = 2 ↔ σ' v = 2) → (∀ v, σ v ≠ 0 → σ' v ≠ 0) →
      g σ' ≤ g σ) :
    PV μN g ≤ PV μS g := by
  set θ : ℝ := 1 - μN 0 / μS 0 with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one hpos]; exact h0
  have hθ1 : θ ≤ 1 := by
    rw [hθ]; have := div_nonneg hN0 hpos.le; linarith
  let μC : Fin 3 × Bool → ℝ := fun x => μS x.1 * bern θ x.2
  let ψ : Fin 3 × Bool → Fin 3 := fun x => if x.1 = 0 ∧ x.2 = true then 1 else x.1
  have hμC : ∀ x, 0 ≤ μC x := fun x => mul_nonneg (hS _) (bern_nonneg hθ0 hθ1 _)
  have e1 : PV μN g = PV (pushW ψ μC) g := by
    apply PV_congr_w
    intro s
    have hdiv : μS 0 * (μN 0 / μS 0) = μN 0 := by field_simp
    fin_cases s <;>
      simp [pushW, μC, ψ, Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_filter, bern]
    · rw [hθ]; linarith
    · rw [hθ]; linarith
    · rw [h2]; ring
  have e2 : PV μS g = PV (pushW Prod.fst μC) g := by
    apply PV_congr_w
    intro s
    simp only [pushW, μC]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, bern]
    rw [Finset.sum_eq_single s]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [e1, e2, ← push, ← push]
  refine PV_mono μC hμC _ _ fun ω => ?_
  apply hg
  · intro v
    simp only [Function.comp, ψ]
    split_ifs with h
    · simp [h.1]
    · rfl
  · intro v hv
    simp only [Function.comp, ψ] at hv ⊢
    split_ifs with h
    · simp
    · exact hv


noncomputable def gS {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (σ : Fin n → Fin 3) : ℝ :=
  if k ≤ (seededComponents G (Finset.univ.filter fun v => σ v ≠ 0)
      (Finset.univ.filter fun v => σ v = 2)).card then 1 else 0

lemma gS_anti {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (σ σ' : Fin n → Fin 3)
    (h2 : ∀ v, σ v = 2 ↔ σ' v = 2) (h0 : ∀ v, σ v ≠ 0 → σ' v ≠ 0) :
    gS G k σ' ≤ gS G k σ := by
  unfold gS
  have hA : (Finset.univ.filter fun v => σ' v = 2) = (Finset.univ.filter fun v => σ v = 2) := by
    ext v; simp [h2 v]
  rw [hA]
  have hle := seeded_antitone G (A := Finset.univ.filter fun v => σ v = 2)
    (W := Finset.univ.filter fun v => σ v ≠ 0) (W' := Finset.univ.filter fun v => σ' v ≠ 0)
    (by intro v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro h; rw [h]; decide)
    (by intro v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h0 v)
  split_ifs with h1 h1' <;> first | (exfalso; omega) | norm_num

def φN (b : Fin 3 → Bool) : Fin 3 :=
  if b 0 = true ∧ b 1 = true ∧ b 2 = true then 2 else if b 0 = true ∧ b 1 = true then 1 else 0

def φS {r : ℕ} (x : (Fin (r + 1) → Bool) × Bool) : Fin 3 :=
  if x.1 0 = true then 2 else if (∃ i, x.1 i = true) ∨ x.2 = true then 1 else 0

lemma pp_val {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (probabilityParameter x : ℝ) = x := by
  simp [probabilityParameter, h0, h1]

lemma pp_nonneg (x : ℝ) : 0 ≤ (probabilityParameter x : ℝ) := (probabilityParameter x).2.1
lemma pp_le_one (x : ℝ) : (probabilityParameter x : ℝ) ≤ 1 := (probabilityParameter x).2.2

lemma φN_eq2 (b : Fin 3 → Bool) : φN b = 2 ↔ b 0 = true ∧ b 1 = true ∧ b 2 = true := by
  unfold φN; split_ifs with h1 h2 <;> simp_all

lemma φN_eq1 (b : Fin 3 → Bool) : φN b = 1 ↔ b 0 = true ∧ b 1 = true ∧ b 2 = false := by
  unfold φN; split_ifs with h1 h2 <;> simp_all

lemma φN_eq0 (b : Fin 3 → Bool) : φN b = 0 ↔ ¬ (b 0 = true ∧ b 1 = true) := by
  unfold φN; split_ifs with h1 h2 <;> simp_all

lemma φS_eq2 {r : ℕ} (x : (Fin (r + 1) → Bool) × Bool) : φS x = 2 ↔ x.1 0 = true := by
  unfold φS; split_ifs with h1 h2 <;> simp_all

lemma φS_eq0 {r : ℕ} (x : (Fin (r + 1) → Bool) × Bool) :
    φS x = 0 ↔ (∀ i, x.1 i = false) ∧ x.2 = false := by
  unfold φS
  split_ifs with h1 h2
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨h, -⟩; simp [h 0] at h1
  · constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨h, h'⟩
      rcases h2 with ⟨i, hi⟩ | h2
      · simp [h i] at hi
      · simp [h'] at h2
  · push Not at h2
    simp only [true_iff]
    exact ⟨fun i => by simpa using h2.1 i, by simpa using h2.2⟩

lemma wN2 (c : Fin 3 → ℝ) :
    pushW φN (fun b => ∏ i, bern (c i) (b i)) 2 = c 0 * c 1 * c 2 := by
  unfold pushW
  have : (Finset.univ.filter fun b : Fin 3 → Bool => φN b = 2) = {fun _ => true} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φN_eq2]
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp
  rw [this, Finset.sum_singleton, Fin.prod_univ_three]
  simp [bern]

lemma wN1 (c : Fin 3 → ℝ) :
    pushW φN (fun b => ∏ i, bern (c i) (b i)) 1 = c 0 * c 1 * (1 - c 2) := by
  unfold pushW
  have : (Finset.univ.filter fun b : Fin 3 → Bool => φN b = 1) = {![true, true, false]} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φN_eq1]
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp
  rw [this, Finset.sum_singleton, Fin.prod_univ_three]
  simp [bern]

lemma wN_total (c : Fin 3 → ℝ) :
    ∑ s, pushW φN (fun b => ∏ i, bern (c i) (b i)) s = 1 := by
  rw [pushW_total]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) => bern (c i) b)]
  exact Finset.prod_eq_one fun i _ => bern_sum _

lemma wS2 {r : ℕ} (c : Fin (r + 1) → ℝ) (a : ℝ) :
    pushW (φS (r := r)) (fun x => (∏ i, bern (c i) (x.1 i)) * bern a x.2) 2 = c 0 := by
  classical
  unfold pushW
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hφ : ∀ (b : Fin (r + 1) → Bool) (c' : Bool), (φS (b, c') = 2) ↔ b 0 = true :=
    fun b c' => φS_eq2 (b, c')
  simp only [hφ]
  have : ∀ b : Fin (r + 1) → Bool, (∑ y : Bool, if b 0 = true then
      (∏ i, bern (c i) (b i)) * bern a y else 0) =
      if b 0 = true then ∏ i, bern (c i) (b i) else 0 := by
    intro b
    split_ifs
    · rw [← Finset.mul_sum, bern_sum, mul_one]
    · simp
  simp only [this]
  rw [← Finset.sum_filter]
  let t : Fin (r + 1) → Finset Bool := fun i => if i = 0 then {true} else Finset.univ
  have hset : (Finset.univ.filter fun b : Fin (r + 1) → Bool => b 0 = true) =
      Fintype.piFinset t := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · intro h i
      split_ifs with hi
      · subst hi; simpa using h
      · exact Finset.mem_univ _
    · intro h
      have := h 0
      simpa using this
  rw [hset, ← Finset.prod_univ_sum, Fin.prod_univ_succ]
  simp only [t, if_pos rfl, Finset.sum_singleton, Fin.succ_ne_zero, if_false, bern_sum,
    Finset.prod_const_one, mul_one]
  simp [bern]

lemma wS0 {r : ℕ} (c : Fin (r + 1) → ℝ) (a : ℝ) :
    pushW (φS (r := r)) (fun x => (∏ i, bern (c i) (x.1 i)) * bern a x.2) 0 =
      (∏ i, (1 - c i)) * (1 - a) := by
  classical
  unfold pushW
  have : (Finset.univ.filter fun x : (Fin (r + 1) → Bool) × Bool => φS x = 0) =
      {((fun _ => false), false)} := by
    ext x
    obtain ⟨b, c'⟩ := x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φS_eq0,
      Prod.mk.injEq, funext_iff]
  rw [this, Finset.sum_singleton]
  simp [bern]

lemma wS_total {r : ℕ} (c : Fin (r + 1) → ℝ) (a : ℝ) :
    ∑ s, pushW (φS (r := r)) (fun x => (∏ i, bern (c i) (x.1 i)) * bern a x.2) s = 1 := by
  rw [pushW_total, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, bern_sum, mul_one]
  rw [← Fintype.prod_sum (fun (i : Fin (r + 1)) (b : Bool) => bern (c i) b)]
  exact Finset.prod_eq_one fun i _ => bern_sum _


lemma sample_compl {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    sampleProbability p E + sampleProbability p (fun W => ¬ E W) = 1 := by
  classical
  unfold sampleProbability
  have hm : MeasurableSet {S : Set (Fin n) | E S.toFinset} := (Set.toFinite _).measurableSet
  have := MeasureTheory.measureReal_add_measureReal_compl (μ := ProbabilityTheory.setBernoulli
    (Set.univ : Set (Fin n)) (probabilityParameter p)) hm
  rw [MeasureTheory.probReal_univ] at this
  convert this using 2
  rfl

noncomputable def cN (p : ℝ) (i : Fin 3) : ℝ :=
  (probabilityParameter (if i.val = 0 then p else 1 / 2) : ℝ)

lemma nested_eq {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) (k : ℕ) :
    nestedProbability p (fun _ W A => k ≤ (seededComponents G W A).card) =
      PV (n := n) (pushW φN (fun b => ∏ i, bern (cN p i) (b i))) (gS G k) := by
  classical
  unfold nestedProbability
  rw [ThinningSprinkling306.ToughCycles.Aux.independentProbability_eq_sum, IND, ← push]
  unfold PV
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  have e1 : (decE ω 0 ∩ decE ω 1) = Finset.univ.filter fun v => (φN ∘ ω) v ≠ 0 := by
    ext v; simp [decE, φN_eq0]
  have e2 : (decE ω 0 ∩ decE ω 1 ∩ decE ω 2) = Finset.univ.filter fun v => (φN ∘ ω) v = 2 := by
    ext v; simp [decE, φN_eq2, and_assoc]
  have key : (k ≤ (seededComponents G (decE ω 0 ∩ decE ω 1) (decE ω 0 ∩ decE ω 1 ∩ decE ω 2)).card)
      ↔ (k ≤ (seededComponents G (Finset.univ.filter fun v => (φN ∘ ω) v ≠ 0)
        (Finset.univ.filter fun v => (φN ∘ ω) v = 2)).card) := by rw [e2, e1]
  dsimp only
  unfold gS
  by_cases h : k ≤ (seededComponents G (decE ω 0 ∩ decE ω 1) (decE ω 0 ∩ decE ω 1 ∩ decE ω 2)).card
  · rw [if_pos h, if_pos (key.1 h)]
  · rw [if_neg h, if_neg (mt key.2 h)]

open Classical in
lemma sprinkle_bound {n r k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin (r + 1) → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (WJ : (Fin (r + 1) → Finset (Fin n)) → Prop) (e2 : ℝ) (he2 : 0 ≤ e2)
    (hC2 : ∀ U, WJ U → (∑ β : Fin n → Bool, (∏ v, bern a (β v)) *
      (if k ≤ (seededComponents G (sprinklingUnion U ∪ dec1 β) (U 0)).card then 1 else 0)) ≤ e2) :
    PV (n := n) (pushW (φS (r := r)) (fun x => (∏ i, bern (c i) (x.1 i)) * bern a x.2)) (gS G k) ≤
      (1 - ∑ ω : Fin n → Fin (r + 1) → Bool, (∏ v, ∏ i, bern (c i) (ω v i)) *
        (if WJ (decE ω) then 1 else 0)) + e2 := by
  rw [← push]
  unfold PV
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin (r + 1) → Bool) (fun _ => Bool)
  rw [Fintype.sum_equiv e (fun ω : Fin n → (Fin (r + 1) → Bool) × Bool =>
      (∏ v, (fun x : (Fin (r + 1) → Bool) × Bool => (∏ i, bern (c i) (x.1 i)) * bern a x.2) (ω v)) *
        (fun ω => gS G k (φS ∘ ω)) ω)
      (fun q => (∏ v, ((∏ i, bern (c i) (q.1 v i)) * bern a (q.2 v))) *
      gS G k (φS ∘ fun v => (q.1 v, q.2 v))) (fun ω => rfl)]
  rw [Fintype.sum_prod_type]
  have hw : ∀ ω1 : Fin n → Fin (r + 1) → Bool, 0 ≤ ∏ v, ∏ i, bern (c i) (ω1 v i) :=
    fun ω1 => Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun i _ =>
      bern_nonneg (hc0 i) (hc1 i) _
  have hinner : ∀ ω1 : Fin n → Fin (r + 1) → Bool,
      (∑ β : Fin n → Bool, (∏ v, ((∏ i, bern (c i) (ω1 v i)) * bern a (β v))) *
        gS G k (φS ∘ fun v => (ω1 v, β v))) ≤
      (∏ v, ∏ i, bern (c i) (ω1 v i)) * ((1 - if WJ (decE ω1) then 1 else 0) + e2) := by
    intro ω1
    simp only [Finset.prod_mul_distrib, mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw ω1)
    have hg : ∀ β : Fin n → Bool, gS G k (φS ∘ fun v => (ω1 v, β v)) =
        if k ≤ (seededComponents G (sprinklingUnion (decE ω1) ∪ dec1 β) (decE ω1 0)).card
        then 1 else 0 := by
      intro β
      have s1 : (Finset.univ.filter fun v => (φS ∘ fun v => (ω1 v, β v)) v ≠ 0) =
          sprinklingUnion (decE ω1) ∪ dec1 β := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, ne_eq,
          φS_eq0, sprinklingUnion, decE, dec1, Finset.mem_union, Finset.mem_biUnion,
          Equiv.coe_fn_mk]
        constructor
        · intro h
          by_contra hc
          push Not at hc
          exact h ⟨fun i => by simpa using hc.1 i, by simpa using hc.2⟩
        · intro h hh
          rcases h with ⟨i, hi⟩ | hb
          · have := hh.1 i
            simp_all
          · have := hh.2
            simp_all
      have s2 : (Finset.univ.filter fun v => (φS ∘ fun v => (ω1 v, β v)) v = 2) = decE ω1 0 := by
        ext v
        simp [φS_eq2, decE]
      unfold gS
      rw [s1, s2]
    simp only [hg]
    by_cases hW : WJ (decE ω1)
    · rw [if_pos hW]
      have := hC2 _ hW
      linarith
    · rw [if_neg hW]
      calc (∑ β : Fin n → Bool, (∏ v, bern a (β v)) * (if k ≤ (seededComponents G
              (sprinklingUnion (decE ω1) ∪ dec1 β) (decE ω1 0)).card then 1 else 0))
          ≤ ∑ β : Fin n → Bool, (∏ v, bern a (β v)) := by
            refine Finset.sum_le_sum fun β _ => ?_
            have h0 : 0 ≤ ∏ v, bern a (β v) :=
              Finset.prod_nonneg fun v _ => bern_nonneg ha0 ha1 _
            split_ifs <;> nlinarith
        _ = 1 := total_1 a
        _ ≤ (1 - 0) + e2 := by linarith
  calc _ ≤ ∑ ω1 : Fin n → Fin (r + 1) → Bool,
        (∏ v, ∏ i, bern (c i) (ω1 v i)) * ((1 - if WJ (decE ω1) then 1 else 0) + e2) :=
        Finset.sum_le_sum fun ω1 _ => hinner ω1
    _ = (1 - ∑ ω : Fin n → Fin (r + 1) → Bool, (∏ v, ∏ i, bern (c i) (ω v i)) *
        (if WJ (decE ω) then 1 else 0)) + e2 := by
      simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, total_r, one_mul]


lemma core {n : ℕ} (G : SimpleGraph (Fin n)) (p t : ℝ) (k : ℕ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 0 < t) (hk : 1 ≤ k) (e2 : ℝ) (he2 : 0 ≤ e2)
    (hC2 : ∀ U : Fin (roundCount k p t + 1) → Finset (Fin n),
      WellJoined G (sprinklingUnion U) (U 0) k t →
      1 - e2 ≤ sampleProbability (p / 8)
        (fun B => (seededComponents G (sprinklingUnion U ∪ B) (U 0)).card ≤ k - 1)) :
    nestedProbability p (fun _ W A => k ≤ (seededComponents G W A).card) ≤
      (1 - sprinklingProbability k p t
        (fun U => WellJoined G (sprinklingUnion U) (U 0) k t)) + e2 := by
  classical
  set m := roundCount k p t with hm
  set q : ℝ := (probabilityParameter (roundProbability k p t) : ℝ) with hq
  let c : Fin (m + 1) → ℝ := fun i =>
    (probabilityParameter (if i.val = 0 then p / 4 else roundProbability k p t) : ℝ)
  let a : ℝ := (probabilityParameter (p / 8) : ℝ)
  have hc0 : ∀ i, 0 ≤ c i := fun i => pp_nonneg _
  have hc1 : ∀ i, c i ≤ 1 := fun i => pp_le_one _
  have hspr : sprinklingProbability k p t (fun U => WellJoined G (sprinklingUnion U) (U 0) k t) =
      ∑ ω : Fin n → Fin (m + 1) → Bool, (∏ v, ∏ i, bern (c i) (ω v i)) *
        (if WellJoined G (sprinklingUnion (decE ω)) (decE ω 0) k t then 1 else 0) := by
    unfold sprinklingProbability
    rw [ThinningSprinkling306.ToughCycles.Aux.independentProbability_eq_sum, IND]
  rw [nested_eq, hspr]
  have hC2' : ∀ U : Fin (m + 1) → Finset (Fin n), WellJoined G (sprinklingUnion U) (U 0) k t →
      (∑ β : Fin n → Bool, (∏ v, bern a (β v)) *
        (if k ≤ (seededComponents G (sprinklingUnion U ∪ dec1 β) (U 0)).card then 1 else 0)) ≤ e2 := by
    intro U hU
    have h1 := hC2 U hU
    have hsum : sampleProbability (p / 8)
        (fun B => k ≤ (seededComponents G (sprinklingUnion U ∪ B) (U 0)).card) =
        ∑ β : Fin n → Bool, (∏ v, bern a (β v)) *
        (if k ≤ (seededComponents G (sprinklingUnion U ∪ dec1 β) (U 0)).card then 1 else 0) := by
      rw [ThinningSprinkling306.ToughCycles.Aux.sampleProbability_eq_sum, SAMP]
      refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      split_ifs <;> rfl
    have hc := sample_compl (p / 8)
      (fun B => k ≤ (seededComponents G (sprinklingUnion U ∪ B) (U 0)).card)
    have heq : (fun B => (seededComponents G (sprinklingUnion U ∪ B) (U 0)).card ≤ k - 1) =
        (fun B => ¬ k ≤ (seededComponents G (sprinklingUnion U ∪ B) (U 0)).card) := by
      funext B; apply propext; omega
    rw [heq] at h1
    rw [← hsum]; linarith
  refine le_trans (compare _ _ ?_ ?_ ?_ ?_ ?_ ?_ (gS G k) (gS_anti G k))
    (sprinkle_bound G c hc0 hc1 a (pp_nonneg _) (pp_le_one _) _ e2 he2 hC2')
  · intro s
    unfold pushW
    exact Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => bern_nonneg (hc0 i) (hc1 i) _)
      (bern_nonneg (pp_nonneg _) (pp_le_one _) _)
  · unfold pushW
    exact Finset.sum_nonneg fun x _ =>
      Finset.prod_nonneg fun i _ => bern_nonneg (pp_nonneg _) (pp_le_one _) _
  -- values
  all_goals
    have hN := wN_total (cN p)
    rw [Fin.sum_univ_three, wN1, wN2] at hN
    have hS := wS_total c a
    rw [Fin.sum_univ_three, wS2, wS0] at hS
    have hcp0 : cN p 0 = p := by simp [cN, pp_val hp0.le hp1]
    have hcp1 : cN p 1 = 1 / 2 := by
      show (probabilityParameter (if (1 : Fin 3).val = 0 then p else 1 / 2) : ℝ) = 1 / 2
      rw [if_neg (by decide)]; exact pp_val (by norm_num) (by norm_num)
    have hcp2 : cN p 2 = 1 / 2 := by
      show (probabilityParameter (if (2 : Fin 3).val = 0 then p else 1 / 2) : ℝ) = 1 / 2
      rw [if_neg (by decide)]; exact pp_val (by norm_num) (by norm_num)
    have hc00 : c 0 = p / 4 := by simp [c, pp_val (by linarith : (0:ℝ) ≤ p / 4) (by linarith)]
    have ha : a = p / 8 := by simp [a, pp_val (by linarith : (0:ℝ) ≤ p / 8) (by linarith)]
    have hprod : ∏ i, (1 - c i) = (1 - p / 4) * (1 - q) ^ m := by
      rw [Fin.prod_univ_succ, hc00]
      congr 1
      have : ∀ i : Fin m, c i.succ = q := by
        intro i; simp [c, hq, Fin.val_succ]
      simp [this]
    have hq0 : 0 ≤ q := pp_nonneg _
    have hq1 : q ≤ 1 := pp_le_one _
    have hmq : (m : ℝ) * q ≤ p / 8 := by
      have hx : 0 < roundProbability k p t := by
        unfold roundProbability
        have : (0 : ℝ) < k := by exact_mod_cast hk
        positivity
      have hqx : q ≤ roundProbability k p t := by
        rw [hq]; simp only [probabilityParameter]
        exact max_le hx.le (min_le_right _ _)
      have hmx : (m : ℝ) ≤ (k : ℝ) * p ^ 2 * t / 128 := by
        rw [hm]; unfold roundCount
        exact Nat.floor_le (by positivity)
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      calc (m : ℝ) * q ≤ ((k : ℝ) * p ^ 2 * t / 128) * roundProbability k p t :=
            mul_le_mul hmx hqx hq0 (by positivity)
        _ = p / 8 := by unfold roundProbability; field_simp; ring
    have hpow : 1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
      have := one_add_mul_le_pow (a := -q) (by linarith) m
      simpa [sub_eq_add_neg] using this
    have hS0 : pushW (φS (r := m)) (fun x => (∏ i, bern (c i) (x.1 i)) * bern a x.2) 0 =
        (1 - p / 4) * (1 - q) ^ m * (1 - p / 8) := by
      rw [wS0, hprod, ha]
    have hlow : 1 - p / 2 ≤ (1 - p / 4) * (1 - q) ^ m * (1 - p / 8) := by
      have h1 : 1 - p / 8 ≤ (1 - q) ^ m := by linarith
      have h2 : 0 ≤ 1 - p / 4 := by linarith
      have h3 : 0 ≤ 1 - p / 8 := by linarith
      calc 1 - p / 2 ≤ (1 - p / 4) * (1 - p / 8) * (1 - p / 8) := by
            nlinarith [sq_nonneg p, mul_nonneg h2 (sq_nonneg p)]
        _ ≤ (1 - p / 4) * (1 - q) ^ m * (1 - p / 8) := by
          apply mul_le_mul_of_nonneg_right _ h3
          exact mul_le_mul_of_nonneg_left h1 h2
    rw [hcp0, hcp1, hcp2] at hN
    rw [hc00, hprod, ha] at hS
  · rw [hS0]; linarith
  · rw [hS0]; nlinarith
  · rw [wN2, wS2, hcp0, hcp1, hcp2, hc00]; ring
  · rw [wN1, wN2, wS2, wS0, hprod, ha, hcp0, hcp1, hcp2, hc00]; linarith

end L42

open L42 in
theorem solution :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ → ℕ) (G : (j : ℕ) → SimpleGraph (Fin (n j))) (p t : ℕ → ℝ),
        Tendsto n atTop atTop →
        (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (∀ᶠ j in atTop, Tough (G j) (t j)) →
        Tendsto (fun j => p j ^ 2 * t j / Real.log (n j : ℝ)) atTop atTop →
        ∀ᶠ j in atTop, ∀ k : ℕ, 2 ≤ k →
          nestedProbability (p j)
            (fun _ W A => k ≤ (seededComponents (G j) W A).card) <
              (2 : ℝ) ^ (-4 * (k : ℝ) * ε * p j ^ 2 * t j) := by
  obtain ⟨c₁, hc₁, h1⟩ := sprinkling_short_connections
  obtain ⟨c₂, hc₂, h2⟩ := final_sprinkling
  set c := min c₁ c₂ with hcdef
  have hc : 0 < c := lt_min hc₁ hc₂
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c / (8 * Real.log 2), by positivity, ?_⟩
  intro n G p t hn hp hG hpt
  have hlog : ∀ᶠ j in atTop, (1 : ℝ) ≤ Real.log (n j : ℝ) := by
    have : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact this.eventually_ge_atTop 1
  have hx : ∀ᶠ j in atTop, Real.log 2 / c + 1 ≤ p j ^ 2 * t j := by
    filter_upwards [hpt.eventually_ge_atTop (Real.log 2 / c + 1), hlog] with j hj1 hj2
    have hl : 0 < Real.log (n j : ℝ) := by linarith
    rw [le_div_iff₀ hl] at hj1
    have : 0 ≤ Real.log 2 / c := by positivity
    nlinarith
  filter_upwards [h1 n G p t hn hp hG hpt, h2 n G p t hn hp hG hpt, hx] with j hj1 hj2 hjx
  intro k hk
  have hp0' : 0 ≤ p j := (hp j).1
  have hp1 : p j ≤ 1 := (hp j).2
  have hxpos : 0 < p j ^ 2 * t j := by
    have : 0 ≤ Real.log 2 / c := by positivity
    linarith
  have ht : 0 < t j := by
    by_contra h; push Not at h
    have : p j ^ 2 * t j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    linarith
  have hp0 : 0 < p j := by
    rcases hp0'.lt_or_eq with h | h
    · exact h
    · rw [← h] at hxpos; simp at hxpos
  set x := p j ^ 2 * t j with hxdef
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have htarget : (2 : ℝ) ^ (-4 * (k : ℝ) * (c / (8 * Real.log 2)) * p j ^ 2 * t j) =
      Real.exp (-(k * c * x / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [hxdef]; field_simp; ring
  rw [htarget]
  have hgap : 2 * Real.exp (-(k * c * x)) < Real.exp (-(k * c * x / 2)) := by
    have hlt : Real.log 2 < k * c * x / 2 := by
      have h1' : Real.log 2 < c * x := by
        have : Real.log 2 / c < x := by linarith
        rw [div_lt_iff₀ hc] at this; linarith
      nlinarith
    have : (2 : ℝ) < Real.exp (k * c * x / 2) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ < _ := Real.exp_lt_exp.2 hlt
    have hsplit : Real.exp (-(k * c * x / 2)) = Real.exp (-(k * c * x)) * Real.exp (k * c * x / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have := Real.exp_pos (-(k * c * x))
    nlinarith
  by_cases hkn : k ≤ n j
  · have hb := core (G j) (p j) (t j) k hp0 hp1 ht (by omega) _ (Real.exp_pos _).le
      (hj2 k hk hkn)
    have hc1 := hj1 k hk hkn
    have e1 : Real.exp (-(k : ℝ) * c₁ * p j ^ 2 * t j) ≤ Real.exp (-(k * c * x)) := by
      apply Real.exp_le_exp.2
      have : c ≤ c₁ := min_le_left _ _
      have : 0 ≤ (k : ℝ) * x := by positivity
      rw [hxdef]; nlinarith
    have e2 : Real.exp (-(k : ℝ) * c₂ * p j ^ 2 * t j) ≤ Real.exp (-(k * c * x)) := by
      apply Real.exp_le_exp.2
      have : c ≤ c₂ := min_le_right _ _
      have : 0 ≤ (k : ℝ) * x := by positivity
      rw [hxdef]; nlinarith
    linarith
  · have hzero : nestedProbability (p j)
        (fun _ W A => k ≤ (seededComponents (G j) W A).card) = 0 := by
      classical
      unfold nestedProbability
      rw [ThinningSprinkling306.ToughCycles.Aux.independentProbability_eq_sum]
      apply Finset.sum_eq_zero
      intro U hU
      exfalso
      have := seeded_card_le (G j) (U 0 ∩ U 1) (U 0 ∩ U 1 ∩ U 2)
      have h' := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hU).2
      simp only at h'
      omega
    rw [hzero]
    exact Real.exp_pos _
