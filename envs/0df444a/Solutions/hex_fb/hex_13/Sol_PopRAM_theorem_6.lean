-- Prove2me | solution 1 for PopRAM.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T17:05:39.750979+00:00
-- url     : https://prove2.me/submissions/0bba0fd9-81b8-4125-8dc9-de7e37234c09

import Definitions.hex_54.hex_3b.Def_PopRAM_Epidemic
import Mathlib
import Definitions.hex_c7.hex_5a.Def_PopRAM_PhaseClock

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Drift

theorem pairCard (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : Pair n ≃ ↥s := Equiv.subtypeEquivRight fun p => by simp [s, Finset.mem_offDiag]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card]
  simp [Nat.mul_sub]

private def splice {X : Type*} (k : ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i < k then p.1 i else p.2 i

private lemma spliceMeas {X : Type*} [MeasurableSpace X] (k : ℕ) : Measurable (splice (X := X) k) := by
  apply measurable_pi_lambda; intro i
  by_cases h : i < k <;> simp [splice,h] <;> fun_prop

private lemma spliceLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (P.prod P).map (splice k) = P := by
  dsimp only
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let l := s.filter (· < k)
  let r := s.filter (fun i => ¬ i < k)
  have pre : splice k ⁻¹' Set.pi (s : Set ℕ) t = (Set.pi (l : Set ℕ) t) ×ˢ (Set.pi (r : Set ℕ) t) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, l,r, Finset.mem_filter]
    constructor
    · intro h; exact ⟨fun i hi => by simpa [splice,hi.2] using h i hi.1,
                       fun i hi => by simpa [splice,hi.2] using h i hi.1⟩
    · rintro ⟨hl,hr⟩ i hi
      by_cases hk : i < k
      · simpa [splice,hk] using hl i ⟨hi,hk⟩
      · simpa [splice,hk] using hr i ⟨hi,hk⟩
  have hmeas := (measurableSet_pi s.countable_toSet).2 (Or.inl fun i _ => ht i)
  rw [Measure.map_apply (spliceMeas k) hmeas, pre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < k) _


private def tail {X : Type*} (ω : ℕ → X) (i : ℕ) := ω (i+1)
private def block {X : Type*} (E : Set X) (U : Set (ℕ → X)) : Set (ℕ → X) :=
  {ω | ω 0 ∈ E ∧ tail ω ∈ U}

private lemma blockMeas {X : Type*} [MeasurableSpace X] {E : Set X} {U : Set (ℕ → X)}
    (hE : MeasurableSet E) (hU : MeasurableSet U) : MeasurableSet (block E U) :=
  ((measurable_pi_apply 0) hE).inter ((show Measurable (tail (X := X)) by unfold tail; fun_prop) hU)

private lemma blockLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set X} {U : Set (ℕ → X)} (hE : MeasurableSet E) (hU : MeasurableSet U) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    P (block E U) = μ E * P U := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hpre : splice 1 ⁻¹' block E U =
      ((fun (ω : ℕ → X) => ω 0) ⁻¹' E) ×ˢ (tail ⁻¹' U) := by
    ext p
    have ht : tail (splice 1 p) = tail p.2 := by funext i; simp [tail,splice]
    change (splice 1 p 0 ∈ E ∧ tail (splice 1 p) ∈ U) ↔ _
    simp [ht,splice]
  have law := spliceLaw μ 1
  change P (block E U) = μ E * P U
  calc
    _ = ((P.prod P).map (splice 1)) (block E U) := by rw [law]
    _ = _ := by
      rw [Measure.map_apply (spliceMeas _) (blockMeas hE hU),hpre,Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply 0) hE,
        ← Measure.map_apply (show Measurable (tail (X := X)) by unfold tail; fun_prop) hU]
      have htail : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : i+1=j+1); omega)
      rw [htail, Measure.infinitePi_map_eval]

private theorem countTails (x : ℕ∞) : (x : ℝ≥0∞) = ∑' k : ℕ, (if (k : ℕ∞) < x then 1 else 0) := by
  classical
  induction x using WithTop.recTopCoe with
  | top =>
    change ENat.toENNReal ⊤ = ∑' k : ℕ, (if (k : ℕ∞) < ⊤ then 1 else 0)
    simp
  | coe m =>
    change ENat.toENNReal (m : ℕ∞) = ∑' k : ℕ, (if (k : ℕ∞) < (m : ℕ∞) then 1 else 0)
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range m)]
    · symm
      calc
        _ = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
        _ = _ := by simp
    · intro k hk; simp_all


variable {Q : Type} {n : ℕ} (δ : Q → Q → Q × Q) (c : Fin n → Q) (S : Set (Fin n → Q))

lemma tailHit (ω : ℕ → Pair n) (k : ℕ) : (k : ℕ∞) < hit δ c S ω ↔ ∀ i ≤ k, run δ c ω i ∉ S := by
  rw [← ENat.natCast_add_one_le_iff, hit]; simp only [le_iInf_iff]
  constructor
  · intro h i hik hi; have hb : k+1 ≤ i := by exact_mod_cast h i hi
    omega
  · intro h i hi; have hki : k+1 ≤ i := by by_contra! lt; exact h i (by omega) hi
    exact_mod_cast hki

lemma hitBy (ω : ℕ → Pair n) (k : ℕ) : hit δ c S ω ≤ k ↔ ∃ i ≤ k, run δ c ω i ∈ S := by
  rw [← not_lt, tailHit]; push Not; rfl


def event (t : ℕ) := {ω | run δ c ω t ∈ S}

private theorem unroll (ω : ℕ → Pair n) (t : ℕ) :
    run δ c ω (t+1) = run δ (step δ c (ω 0)) (tail ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => step δ x (ω (t+1))) ih

private theorem decomp (t : ℕ) :
    event δ c S (t+1) = ⋃ p : Pair n, block {p} (event δ (step δ c p) S t) := by
  ext ω; simp [event,block,unroll]

theorem measurableEvent (t : ℕ) : MeasurableSet (event δ c S t) := by
  induction t generalizing c with
  | zero => by_cases h : c ∈ S <;> simp [event,run,h]
  | succ t ih => rw [decomp]; exact MeasurableSet.iUnion fun p => blockMeas MeasurableSet.of_discrete (ih _)

noncomputable def prob (t : ℕ) := (sched n).real (event δ c S t)
noncomputable def denom (n : ℕ) : ℝ := Fintype.card (Pair n)

theorem capacity (hn : 2 ≤ n) : denom n = (n : ℝ)*(n-1) := by
  rw [denom,pairCard,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)]; norm_num

theorem positive (hn : 2 ≤ n) : 0 < denom n := by
  rw [capacity hn]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

theorem probability (hn : 2 ≤ n) : IsProbabilityMeasure (sched n) := by rw [sched,dif_pos hn]; infer_instance

theorem next (hn : 2 ≤ n) (t : ℕ) :
    prob δ c S (t+1) ≤ (∑ p : Pair n, prob δ (step δ c p) S t) / denom n := by
  classical
  let μ := (pairPMF n hn).toMeasure
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  have law : sched n = M := dif_pos hn
  have atom (p : Pair n) : μ.real {p} = (denom n)⁻¹ := by
    let : Nonempty (Pair n) := ⟨p⟩
    simp only [measureReal_def,μ,pairPMF,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp [denom]
  unfold prob; rw [law,decomp,div_eq_inv_mul,Finset.mul_sum]
  apply (measureReal_iUnion_fintype_le _).trans; apply Finset.sum_le_sum
  intro p _
  have eq : M.real (block {p} (event δ (step δ c p) S t)) = μ.real {p} * M.real (event δ (step δ c p) S t) := by
    simp only [measureReal_def,show M (block {p} (event δ (step δ c p) S t)) = _ from
      blockLaw μ MeasurableSet.of_discrete (measurableEvent ..),ENNReal.toReal_mul]; rfl
  rw [eq,atom]

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Drift

variable {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {c : Fin n → Q} {S : Set (Fin n → Q)}
  {I : (Fin n → Q) → Prop} {V : (Fin n → Q) → ℝ}

theorem runInvariant (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c) (ω : ℕ → Pair n) (t) :
    I (run δ c ω t) := by
  induction t with
  | zero => exact hc
  | succ t ih => exact closed _ ih _

theorem fixedTime (hn : 2 ≤ n) (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c)
    (pos : ∀ c, I c → 0 ≤ V c) (high : ∀ c, I c → c ∈ S → 1 ≤ V c) (r : ℝ)
    (drift : ∀ c, I c → (∑ p : Pair n, V (step δ c p)) ≤ denom n * ((1+r) * V c)) (t : ℕ) :
    prob δ c S t ≤ Real.exp (t * r) * V c := by
  classical
  have inst := probability hn
  induction t generalizing c with
  | zero =>
    by_cases h : c ∈ S
    · simpa [prob,event,run,h] using high c hc h
    · simpa [prob,event,run,h] using pos c hc
  | succ t ih =>
    apply (next δ c S hn t).trans
    apply (div_le_iff₀ (positive hn)).mpr
    calc
      _ ≤ ∑ p : Pair n, Real.exp (t*r) * V (step δ c p) := Finset.sum_le_sum fun p _ => ih (closed c hc p)
      _ ≤ Real.exp (t*r) * (denom n * ((1+r) * V c)) := by
        rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (drift c hc) (Real.exp_pos _).le
      _ ≤ Real.exp (t*r) * (denom n * (Real.exp r * V c)) := by
        have := pos c hc; have := positive hn
        gcongr; simpa [add_comm] using Real.add_one_le_exp r
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]; ring

open scoped Classical in
theorem expected (hn : 2 ≤ n) (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c)
    (pos : ∀ c, I c → 0 ≤ V c)
    (drift : ∀ c, I c → (∑ p : Pair n, V (step δ c p)) ≤ denom n * (V c - if c ∈ S then 0 else 1)) :
    sched n {ω | hit δ c S ω = ⊤} = 0 ∧ ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂sched n ≤ ENNReal.ofReal (V c) := by
  classical
  have inst := probability hn
  have partialBound (t : ℕ) (c : Fin n → Q) (hc : I c) : (∑ k ∈ Finset.range t, prob δ c Sᶜ k) ≤ V c := by
    induction t generalizing c with
    | zero => simpa using pos c hc
    | succ t ih =>
      rw [Finset.sum_range_succ']
      have init : prob δ c Sᶜ 0 = if c ∈ S then 0 else 1 := by by_cases h : c ∈ S <;> simp [prob,event,run,h]
      rw [init,←le_sub_iff_add_le]
      calc
        _ ≤ ∑ k ∈ Finset.range t, (∑ p : Pair n, prob δ (step δ c p) Sᶜ k) / denom n :=
          Finset.sum_le_sum fun k _ => next δ c Sᶜ hn k
        _ ≤ _ := by
          rw [←Finset.sum_div,Finset.sum_comm,div_le_iff₀ (positive hn),mul_comm _ (denom n)]
          exact (Finset.sum_le_sum fun p _ => ih _ (closed c hc p)).trans (drift c hc)
  have bound : (∑' k, sched n (event δ c Sᶜ k)) ≤ ENNReal.ofReal (V c) := by
    apply ENNReal.tsum_le_of_sum_range_le; intro m
    have a := ENNReal.ofReal_le_ofReal (partialBound m c hc)
    unfold prob at a
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => measureReal_nonneg)] at a
    simpa only [prob,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using a
  constructor
  · let never := {ω | hit δ c S ω = ⊤}
    have le : (∑' _k : ℕ, sched n never) ≤ ENNReal.ofReal (V c) := by
      apply le_trans _ bound; apply ENNReal.tsum_le_tsum; intro k; apply measure_mono
      intro ω h; exact (tailHit δ c S ω k).mp (by rw [show hit δ c S ω = ⊤ from h]; simp) k le_rfl
    by_contra ne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero ne] at le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp le)
  · have hm := measurableEvent δ c Sᶜ
    calc
      _ ≤ ∫⁻ ω, ∑' k, (event δ c Sᶜ k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞) ω ∂sched n := by
        apply lintegral_mono; intro ω; dsimp only; rw [countTails]; apply ENNReal.tsum_le_tsum; intro k
        split
        · rename_i h; rw [Set.indicator_of_mem (show ω ∈ event δ c Sᶜ k from (tailHit δ c S ω k).mp h k le_rfl)]; rfl
        · exact bot_le
      _ ≤ _ := by
        rw [lintegral_tsum (f := fun k => (event δ c Sᶜ k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞))
          (fun k => (measurable_const.indicator (hm k)).aemeasurable)]
        simp only [lintegral_indicator_one (hm _)]; exact bound

end PopRAM.Drift

set_option autoImplicit false
namespace PopRAM.Drift
variable {n : ℕ} {Q : Type}

theorem effects {R : Type} [AddCommMonoid R] (δ : Q → Q → Q × Q) (c : Fin n → Q) (p : Pair n) (f : Q → R) :
    (∑ a, f (step δ c p a)) + (f (c p.1.1) + f (c p.1.2)) =
    (∑ a, f (c a)) + (f (δ (c p.1.1) (c p.1.2)).1 + f (δ (c p.1.1) (c p.1.2)).2) := by
  classical
  obtain ⟨⟨i,j⟩,hne⟩ := p
  change i ≠ j at hne
  let u (a : Fin n) := f (c a)
  let v (a : Fin n) := f (step δ c ⟨(i,j),hne⟩ a)
  have splitF (w : Fin n → R) : ∑ a, w a = (∑ a ∈ (Finset.univ.erase i).erase j, w a) + w j + w i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
        Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have eq : ∑ a ∈ (Finset.univ.erase i).erase j, v a = ∑ a ∈ (Finset.univ.erase i).erase j, u a := by
    apply Finset.sum_congr rfl; intro a ha
    have hj := (Finset.mem_erase.mp ha).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [u,v,step,hi,hj]
  change (∑ a, v a) + _ = (∑ a, u a) + _
  rw [splitF v,splitF u,eq]; simp [v,u,step,hne.symm]; ac_rfl

theorem changeCount (δ : Q → Q → Q × Q) (c : Fin n → Q) (p : Pair n) (A : Q → Prop) [DecidablePred A] :
    countIn (step δ c p) A + ((if A (c p.1.1) then 1 else 0) + (if A (c p.1.2) then 1 else 0)) =
    countIn c A + ((if A (δ (c p.1.1) (c p.1.2)).1 then 1 else 0) + (if A (δ (c p.1.1) (c p.1.2)).2 then 1 else 0)) := by
  simpa only [countIn,Finset.card_filter] using effects δ c p (fun x => if A x then 1 else (0 : ℕ))

theorem rectangle (A B : Finset (Fin n)) (disj : ∀ x ∈ A, x ∉ B) (weight : Fin n → ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ B then weight p.1.1 else 0) =
      (B.card : ℝ) * ∑ x ∈ A, weight x := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ = ∑ z ∈ A ×ˢ B, weight z.1 := by
      apply Finset.sum_bij (fun p _ => p.val)
      · intro p hp; simpa using (Finset.mem_filter.mp hp).2
      · intro p _ q _ h; exact Subtype.ext h
      · rintro ⟨i,j⟩ h; obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
        have ne : i ≠ j := by intro e; subst j; exact disj i hi hj
        exact ⟨⟨(i,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩
      · intro _ _; rfl
    _ = _ := by rw [Finset.sum_product,Finset.mul_sum]; simp

theorem pairs (A B : Finset (Fin n)) (disj : ∀ x ∈ A, x ∉ B) (a : ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ B then a else 0) = (A.card : ℝ) * B.card * a := by
  rw [rectangle A B disj (fun _ => a),Finset.sum_const,nsmul_eq_mul]; ring

theorem duelPairs (A : Finset (Fin n)) (a : ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ A then a else 0) = ((A.card*(A.card-1) : ℕ) : ℝ) * a := by
  classical
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have eq : (Finset.univ.filter (fun p : Pair n => p.1.1 ∈ A ∧ p.1.2 ∈ A)).card = A.offDiag.card := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp; obtain ⟨x,y⟩ := (Finset.mem_filter.mp hp).2; exact Finset.mem_offDiag.mpr ⟨x,y,p.property⟩
    · intro p _ q _ h; exact Subtype.ext h
    · rintro ⟨i,j⟩ h; obtain ⟨hi,hj,ne⟩ := Finset.mem_offDiag.mp h
      exact ⟨⟨(i,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩
  rw [eq,Finset.offDiag_card]; simp [Nat.mul_sub]

end PopRAM.Drift

set_option autoImplicit false
namespace PopRAM.Infection
open Drift
variable {n : ℕ}

abbrev infected (c : Fin n → Bool) := Finset.univ.filter fun x => c x = true
abbrev k (c : Fin n → Bool) := (infected c).card

theorem update (c : Fin n → Bool) (p : Pair n) :
    k (step epidemicδ c p) = if p.val.1 ∈ infected c ∧ p.val.2 ∉ infected c then k c+1 else k c := by
  have h := changeCount epidemicδ c p (· = true)
  unfold k infected
  cases a : c p.val.1 <;> cases b : c p.val.2 <;> simp [a,b,epidemicδ,countIn] at h ⊢ <;> omega

theorem closed (c : Fin n → Bool) (h : 1 ≤ k c) (p : Pair n) : 1 ≤ k (step epidemicδ c p) := by
  rw [update]; split <;> omega

theorem cap (c : Fin n → Bool) : k c ≤ n := by simpa using Finset.card_le_univ (infected c)

theorem full (c : Fin n → Bool) : k c = n ↔ ∀ b, c b = true := by
  have eq : k c = n ↔ infected c = Finset.univ := by rw [← Finset.card_eq_iff_eq_univ]; simp [k]
  rw [eq]; simp [infected,Finset.eq_univ_iff_forall]

theorem mass (c : Fin n → Bool) (f : ℝ → ℝ) :
    (∑ p : Pair n, f (k (step epidemicδ c p))) = denom n * f (k c) +
      (k c : ℝ) * (n - (k c : ℝ)) * (f ((k c : ℝ)+1) - f (k c)) := by
  classical
  let B := (infected c)ᶜ
  have size : (B.card : ℝ) = n - (k c : ℝ) := by rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub (cap c)]
  have dis : ∀ x ∈ infected c, x ∉ B := by simp [B]
  rw [←size,←pairs _ B dis]
  have base : denom n * f (k c) = ∑ _ : Pair n, f (k c) := by simp [denom]
  rw [base,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
  rw [update]; simp only [B,Finset.mem_compl]; split <;> push_cast <;> ring

private theorem increment (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    x*((x+1)^m-x^m) ≤ 3^m*x^m := by
  have xp : 0 < x := by linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc
      _ = (x+1)*(x*((x+1)^m-x^m)) + x*x^m := by ring
      _ ≤ (2*x)*(3^m*x^m)+x*(3^m*x^m) := by
        have h3 : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
        have xp' : x^m ≤ 3^m*x^m := le_mul_of_one_le_left (by positivity) h3
        exact add_le_add (mul_le_mul (by linarith) ih (mul_nonneg xp.le (sub_nonneg.mpr (pow_le_pow_left₀ xp.le (by linarith) m))) (by positivity)) (mul_le_mul_of_nonneg_left xp' xp.le)
      _ = _ := by ring

private noncomputable def earlyFn (n m : ℕ) (x : ℝ) := x^m/(n:ℝ)^m
private noncomputable def lateFn (n : ℕ) (x : ℝ) := n*((n:ℝ)-x)/x

theorem early (hn : 2 ≤ n) (c : Fin n → Bool) (initial : k c = 1) (m t : ℕ) :
    prob epidemicδ c {z | ∀ b, z b = true} t ≤ Real.exp (t*(3^m/(n:ℝ))) * (1/(n:ℝ)^m) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let V := fun z : Fin n → Bool => earlyFn n m (k z)
  have start : V c = 1 / (n:ℝ)^m := by simp [V,earlyFn,initial]
  rw [←start]
  refine fixedTime hn closed initial.ge (fun z _ => by unfold V earlyFn; positivity) ?_ _ ?_ t
  · intro z _ all; change ∀ b, z b = true at all; simp [V,earlyFn,(full z).mpr all,np.ne']
  intro z hz
  have lo : (1:ℝ) ≤ k z := by exact_mod_cast hz
  have hi : (k z:ℝ) ≤ n := by exact_mod_cast cap z
  unfold V; rw [mass,capacity hn]; unfold earlyFn
  have h := mul_le_mul_of_nonneg_left (increment (k z) lo m) (sub_nonneg.mpr hi)
  have h' := h.trans (mul_le_mul_of_nonneg_right (show (n:ℝ) - k z ≤ n - 1 by linarith) (by positivity))
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h' np.le]

theorem late (hn : 2 ≤ n) (c : Fin n → Bool) (initial : k c = 1) (t : ℕ) :
    prob epidemicδ c {z | ¬∀ b, z b = true} t ≤ Real.exp (t*(-1/(2*(n:ℝ)))) * ((n:ℝ)^2) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let V := fun z : Fin n → Bool => lateFn n (k z)
  have start : V c ≤ (n:ℝ)^2 := by simp [V,lateFn,initial]; nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left start (Real.exp_pos _).le)
  refine fixedTime hn closed initial.ge ?_ ?_ _ ?_ t
  · intro z _; have h : (0:ℝ) ≤ n - (k z : ℝ) := sub_nonneg.mpr (by exact_mod_cast cap z)
    unfold V lateFn; positivity
  · intro z hz bad
    have lt : k z < n := lt_of_le_of_ne (cap z) (fun h => bad ((full z).mp h))
    have hi : (k z:ℝ)+1 ≤ n := by exact_mod_cast lt
    have lo : (1:ℝ) ≤ k z := by exact_mod_cast hz
    unfold V lateFn; rw [le_div_iff₀ (by linarith : (0:ℝ) < k z)]; nlinarith
  intro z hz
  have lo : (1:ℝ) ≤ k z := by exact_mod_cast hz
  have hi : (k z:ℝ) ≤ n := by exact_mod_cast cap z
  unfold V; rw [mass,capacity hn]; unfold lateFn
  have kp : (0:ℝ) < k z := by linarith
  have aux : ((n:ℝ)-1)*((k z:ℝ)+1) ≤ 2*n*(k z:ℝ) := by nlinarith
  field_simp; nlinarith [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hi)]

end PopRAM.Infection

set_option autoImplicit false
namespace PopRAM.Fine

abbrev Stamp := Bool × ℕ

def update (x y : Stamp) : Stamp × Stamp :=
  ((x.1,if x.1 then max x.2 (y.2+1) else x.2),(y.1,max x.2 y.2))

variable {n : ℕ} {a : Fin n} {c d : Fin n → Stamp}

def seed (a : Fin n) (b : Fin n) : Stamp := (decide (b = a),0)

structure Good (a : Fin n) (c : Fin n → Stamp) : Prop where
  role : ∀ b, (c b).1 = true ↔ b = a
  top : ∀ b, (c b).2 ≤ (c a).2

abbrev tick (c : Fin n → Stamp) (p : Pair n) := step update c p

theorem start (a : Fin n) : Good a (seed a) := ⟨fun _ => by simp [seed],fun _ => le_rfl⟩

theorem grow (c : Fin n → Stamp) (p : Pair n) (b) : (c b).2 ≤ (tick c p b).2 := by
  unfold tick step; split
  · rename_i e; rw [e]; simp [update]; split <;> omega
  · split
    · rename_i e; rw [e]; exact le_max_right _ _
    · exact le_rfl

theorem closed (c : Fin n → Stamp) (h : Good a c) (p : Pair n) : Good a (tick c p) := by
  constructor
  · intro b; rw [←h.role b]; unfold tick step; split_ifs <;> subst_vars <;> rfl
  intro b; by_cases e : b = a
  · subst b; exact le_rfl
  apply le_trans _ (grow c p a)
  unfold tick step; split
  · rename_i eq; rw [←eq]; simp only [update,h.role,if_neg e]; exact h.top b
  · split
    · exact max_le (h.top _) (h.top _)
    · exact h.top b

theorem limit (h : Good a c) (p : Pair n) : (tick c p a).2 ≤ (c a).2 + 1 := by
  have l := h.top p.val.1; have r := h.top p.val.2
  unfold tick step; split_ifs <;> simp [update] <;> (try split_ifs) <;> omega

theorem transmit (p : Pair n) : (c p.val.1).2 ≤ (tick c p p.val.2).2 := by
  simp [tick,step,p.property.symm,update]

theorem dominates (h : Good a c) (k : Good a d) (le : ∀ b, (c b).2 ≤ (d b).2) (p : Pair n) :
    ∀ b, (tick c p b).2 ≤ (tick d p b).2 := by
  intro b; have li := le p.val.1; have lj := le p.val.2; have lb := le b
  unfold tick step; split_ifs <;> (try simp only [update,h.role,k.role]) <;> (try split_ifs) <;> omega

theorem shift (c : Fin n → Stamp) (k : ℕ) (p : Pair n) (b : Fin n) :
    tick (fun i => ((c i).1,(c i).2+k)) p b = ((tick c p b).1,(tick c p b).2+k) := by
  unfold tick step update; split_ifs <;> simp <;> omega

end PopRAM.Fine

set_option autoImplicit false
namespace PopRAM.Fine
open Drift
variable {n : ℕ} {a : Fin n} {c : Fin n → Stamp}

def weight (n : ℕ) (x : Stamp) := n^x.2
def total (c : Fin n → Stamp) := ∑ b, weight n (c b)

private theorem pay (h : Good a c) (p : Pair n) :
    total (tick c p) ≤ total c + (weight n (c p.val.1) + if p.val.1 = a then weight n (c p.val.2)*n else 0) := by
  have eq := effects update c p (weight n)
  have pair : weight n (update (c p.val.1) (c p.val.2)).1 + weight n (update (c p.val.1) (c p.val.2)).2 ≤
      weight n (c p.val.1) + weight n (c p.val.2) +
        (weight n (c p.val.1) + if p.val.1 = a then weight n (c p.val.2)*n else 0) := by
    simp only [weight,update,h.role]
    have split (i j : ℕ) : n^(max i j) ≤ n^i + n^j := by
      rcases le_total i j with e|e
      · rw [max_eq_right e]; omega
      · rw [max_eq_left e]; omega
    have b := split (c p.val.1).2 (c p.val.2).2
    split
    · have u := split (c p.val.1).2 ((c p.val.2).2+1); rw [pow_succ] at u; omega
    · omega
  unfold total tick; omega

private theorem sumCap (f : Fin n × Fin n → ℕ) : (∑ p : Pair n, f p.val) ≤ ∑ i, ∑ j, f (i,j) := by
  rw [←Fintype.sum_prod_type]
  have injective : Function.Injective (fun p : Pair n => p.val) := fun _ _ => Subtype.ext
  rw [←Finset.sum_image (f := f) (s := Finset.univ) injective.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem average (h : Good a c) :
    ∑ p : Pair n, total (tick c p) ≤ Fintype.card (Pair n) * total c + 2*n*total c := by
  let f := fun p : Fin n × Fin n => weight n (c p.1) + if p.1 = a then weight n (c p.2)*n else 0
  apply (Finset.sum_le_sum (s := Finset.univ) fun p _ => pay h p).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  apply Nat.add_le_add_left
  apply (sumCap f).trans
  simp only [f,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,←Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => if i = a then weight n (c j)*n else 0)]
  simp [total,←Finset.sum_mul]; exact le_of_eq (by ring)

private theorem ratio (hn : 2 ≤ n) (h : Good a c) (b : ℝ) (bp : 0 < b) :
    (∑ p, (total (tick c p):ℝ)/b) ≤ denom n * ((1+4/(n:ℝ)) * (total c / b)) := by
  have aux : (∑ p, (total (tick c p):ℝ)) ≤ denom n * total c + 2*(n:ℝ)*total c := by
    unfold denom; exact_mod_cast average h
  rw [←Finset.sum_div,←mul_div_assoc,←mul_div_assoc]; apply div_le_div_of_nonneg_right _ bp.le
  apply aux.trans; rw [capacity hn]
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) (total c)]

theorem fast (hn : 2 ≤ n) (a : Fin n) (m T : ℕ) :
    prob update (seed a) {z | m ≤ (z a).2} T ≤ Real.exp ((T:ℝ) * (4/n)) * (n/(n:ℝ)^m) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let V (z : Fin n → Stamp) := (total z:ℝ)/(n:ℝ)^m
  have init : V (seed a) = (n:ℝ)/(n:ℝ)^m := by simp [V,total,weight,seed]
  rw [←init]
  apply fixedTime hn closed (start a) (fun _ _ => by unfold V; positivity) _ _ (fun _ h => ratio hn h _ (by positivity)) T
  intro z _ high; change m ≤ (z a).2 at high
  have fit : n^m ≤ total z := (Nat.pow_le_pow_right (by omega : 0<n) high).trans
    (Finset.single_le_sum (s := Finset.univ) (f := fun b => weight n (z b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  apply (one_le_div (by positivity : 0 < (n:ℝ)^m)).mpr; exact_mod_cast fit

end PopRAM.Fine

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Fine
open Drift
variable {n : ℕ}

def shiftBy (s : ℕ) (ω : ℕ → Pair n) (i : ℕ) := ω (s+i)

theorem shiftProb (hn : 2 ≤ n) (s : ℕ) {E : Set (ℕ → Pair n)} (h : MeasurableSet E) :
    (sched n).real (shiftBy s ⁻¹' E) = (sched n).real E := by
  have measurable : Measurable (shiftBy (n := n) s) := by unfold shiftBy; fun_prop
  have law : (sched n).map (shiftBy s) = sched n := by
    rw [sched,dif_pos hn]; exact Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : s+i=s+j); omega)
  rw [measureReal_def,←Measure.map_apply measurable h,law]; rfl

theorem restart {Q : Type} (δ : Q → Q → Q × Q) (c : Fin n → Q) (ω : ℕ → Pair n) (s t : ℕ) :
    run δ c ω (s+t) = run δ (run δ c ω s) (shiftBy s ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,run,ih]; rfl



end PopRAM.Fine

set_option autoImplicit false
namespace PopRAM.Fine
open Drift
variable {n : ℕ} {a : Fin n} {c : Fin n → Stamp} {ω : ℕ → Pair n} {T r : ℕ}

def spark (a : Fin n) (b : Fin n) := decide (b = a)

structure Pass (a : Fin n) (ω : ℕ → Pair n) (T r : ℕ) : Prop where
  spread : ∀ b, run epidemicδ (spark a) ω T b = true
  speed : (run update (seed a) ω T a).2 < r

theorem mono (c : Fin n → Stamp) (ω : ℕ → Pair n) (b : Fin n) : Monotone (fun t => (run update c ω t b).2) :=
  monotone_nat_of_le_succ (fun _ => grow _ _ _)

theorem carry (h : Good a c) (ω : ℕ → Pair n) (t : ℕ) :
    ∀ b, run epidemicδ (spark a) ω t b = true → (c a).2 ≤ (run update c ω t b).2 := by
  induction t with
  | zero => intro b e; simp [run,spark] at e; subst b; exact le_rfl
  | succ t ih =>
    intro b e
    have stay (yes : run epidemicδ (spark a) ω t b = true) := (ih b yes).trans (grow (run update c ω t) (ω t) b)
    rw [run,step] at e
    split at e
    · rename_i eq; subst b; exact stay e
    · split at e
      · rename_i eq; subst b; simp only [epidemicδ,Bool.or_eq_true] at e
        exact e.elim (fun hi => (ih _ hi).trans (transmit (ω t))) stay
      · exact stay e

theorem Pass.starts (p : Pass a ω T r) (hn : 2 ≤ n) : ∃ t < T, (ω t).val.1 = a := by
  by_contra! bad
  have eq (s) (le : s ≤ T) : run epidemicδ (spark a) ω s = spark a := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [run,ih (by omega)]; funext b; unfold step epidemicδ spark
      split_ifs <;> subst_vars <;> simp [bad s (by omega)]
  have all := p.spread; rw [eq T le_rfl] at all; simp [spark] at all
  have e := (all ⟨0,by omega⟩).trans (all ⟨1,by omega⟩).symm
  simp [Fin.ext_iff] at e

theorem Pass.top (p : Pass a ω T r) (h : Good a c) : (run update c ω T a).2 < (c a).2 + r := by
  let z := run update (seed a) ω
  let d := fun t b => ((z t b).1,(z t b).2+(c a).2)
  have upper (t) : ∀ b, (run update c ω t b).2 ≤ (d t b).2 := by
    induction t with
    | zero => intro b; exact (h.top b).trans (Nat.le_add_left _ _)
    | succ t ih =>
      have hz := runInvariant closed (start a) ω t
      have gd : Good a (d t) := ⟨hz.role,fun b => Nat.add_le_add_right (hz.top b) _⟩
      intro b; have e := dominates (runInvariant closed h ω t) gd ih (ω t) b
      unfold d at e; rw [shift] at e; exact e
  exact (upper T a).trans_lt (by change (run update (seed a) ω T a).2 + _ < _; have := p.speed; omega)

theorem Pass.advance (p : Pass a ω T r) (hn : 2 ≤ n) (h : Good a c) {k : ℕ}
    (all : ∀ b, k ≤ (c b).2) : k+1 ≤ (run update c ω T a).2 := by
  obtain ⟨t,lt,e⟩ := p.starts hn
  refine le_trans ?_ (mono c ω a (show t+1 ≤ T by omega))
  have pos := (all (ω t).val.2).trans (mono c ω _ (Nat.zero_le t))
  have role := (runInvariant closed h ω t).role _ |>.mpr e
  change k+1 ≤ (run update c ω (t+1) a).2
  rw [run,step,if_pos e.symm]; simp only [update,role,if_true]; exact le_max_of_le_right (Nat.succ_le_succ pos)

abbrev state (a : Fin n) (ω : ℕ → Pair n) := run update (seed a) ω
abbrev level (a : Fin n) (ω : ℕ → Pair n) (t : ℕ) := (state a ω t a).2

def Grid (a : Fin n) (ω : ℕ → Pair n) (T r J : ℕ) := ∀ j < J, Pass a (shiftBy (j*T) ω) T r

variable {J : ℕ}

theorem Grid.next (h : Grid a ω T r J) {j} (hj : j < J) :
    level a ω ((j+1)*T) < level a ω (j*T)+r ∧ ∀ b, level a ω (j*T) ≤ (state a ω ((j+1)*T) b).2 := by
  have g := runInvariant closed (start a) ω (j*T)
  unfold level state; rw [Nat.succ_mul,restart]
  exact ⟨(h j hj).top g,fun b => carry g _ _ b ((h j hj).spread b)⟩

theorem Grid.stride (h : Grid a ω T r J) (hn : 2 ≤ n) (j k : ℕ) (hj : j+2*k ≤ J) :
    level a ω (j*T)+k ≤ level a ω ((j+2*k)*T) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i := j+2*k
    have hi : i+1 < J := by unfold i; omega
    have up := (h (i+1) hi).advance hn (runInvariant closed (start a) ω ((i+1)*T)) (h.next (show i<J by omega)).2
    rw [←restart,←Nat.succ_mul] at up
    rw [show j+2*(k+1) = i+1+1 by unfold i; omega]
    exact (Nat.succ_le_succ (ih (by omega))).trans up

theorem Grid.narrow (h : Grid a ω T r J) (hr : 0 < r) (ht : 0 < T) {u} (hu : u < J*T) (b) :
    level a ω u < (state a ω u b).2 + 2*r := by
  let j := u/T
  have lo : j*T ≤ u := Nat.div_mul_le_self _ _
  have hi : u < (j+1)*T := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hj : j < J := (Nat.div_lt_iff_lt_mul ht).mpr hu
  have bound := (mono (seed a) ω a hi.le).trans_lt (h.next hj).1
  have prev : level a ω (j*T) < (state a ω (j*T) b).2 + r := by
    revert hj; generalize j = i; intro hiJ; cases i with
    | zero => simpa [level,state,run,seed] using hr
    | succ j =>
      have H := h.next (show j < J by omega)
      exact H.1.trans_le (Nat.add_le_add_right (H.2 b) _)
  have last : level a ω u < (state a ω u b).2 + r + r :=
    bound.trans_le (Nat.add_le_add_right (prev.le.trans (Nat.add_le_add_right (mono _ _ b lo) _)) _)
  omega

end PopRAM.Fine

set_option autoImplicit false
namespace PopRAM.Fine
open Drift ClockState
variable {n m : ℕ} {a : Fin n} {c : Fin n → Stamp} {ω : ℕ → Pair n} {T r J : ℕ}

def decode (m : ℕ) (z : Stamp) : ClockState := node z.1 (z.2/m) (z.2%m+1)

theorem divEq (hm : 0 < m) {x t : ℕ} (lo : t*m ≤ x) (hi : x < (t+1)*m) : x/m = t :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hi)) ((Nat.le_div_iff_mul_le hm).mpr lo)

private theorem divGap (hm : 0 < m) {x y : ℕ} (h : x ≤ y+m) : x/m ≤ y/m+1 := by
  have top : y < (y/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul hm).mpr
  rw [Nat.succ_mul (y/m+1)]; omega

private theorem lex (hm : 0 < m) (x y : ℕ) : tsLt (x/m) (x%m+1) (y/m) (y%m+1) ↔ x < y := by
  have hx := Nat.mod_add_div x m; have hy := Nat.mod_add_div y m
  unfold tsLt
  constructor
  · rintro (lt|⟨e,l⟩)
    · by_contra! e; exact lt.not_ge (Nat.div_le_div_right e)
    · rw [e] at hx; omega
  · intro lt; have e : x/m ≤ y/m := Nat.div_le_div_right lt.le
    rcases e.eq_or_lt with eq|le
    · rw [eq] at hx; exact .inr ⟨eq,by omega⟩
    · exact .inl le

private theorem bump (hm : 0 < m) (x : ℕ) :
    decode m (true,x+1) = if x%m+1 < m then node true (x/m) (x%m+1+1) else node true (x/m+1) 1 := by
  have e : x%m + x/m*m = x := by rw [mul_comm (x/m)]; exact Nat.mod_add_div x m
  have r := Nat.mod_lt x hm
  have e' : (x+1)%m + (x+1)/m*m = x+1 := by rw [mul_comm ((x+1)/m)]; exact Nat.mod_add_div _ _
  simp only [decode]; split
  · have q : (x+1)/m = x/m := divEq hm (by omega) (by rw [Nat.succ_mul]; omega)
    rw [q] at e' ⊢; rw [show (x+1)%m = x%m+1 by omega]
  · have q : (x+1)/m = x/m+1 := divEq hm (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul,Nat.succ_mul]; omega)
    rw [q,Nat.succ_mul] at e'; rw [q,show (x+1)%m = 0 by omega]

private theorem pair (hm : 0 < m) (b d : Bool) (x y : ℕ)
    (first : b = true → y ≤ x ∧ d = false) (second : d = true → x ≤ y ∧ b = false)
    (gap : x ≤ y+m) (rev : y ≤ x+m) :
    clockδ m (decode m (b,x)) (decode m (d,y)) =
      (decode m (update (b,x) (d,y)).1, decode m (update (b,x) (d,y)).2) := by
  have l := divGap hm gap; have u := divGap hm rev
  have bad : ¬ (y/m+1 < x/m ∨ x/m+1 < y/m) := by omega
  have bx : ¬ (b = true ∧ d = false ∧ x < y) := fun e => e.2.2.not_ge (first e.1).1
  have dy : ¬ (b = false ∧ d = true ∧ y < x) := fun e => e.2.2.not_ge (second e.2.1).1
  conv_lhs => simp only [decode,clockδ,lex hm,if_neg bad,if_neg bx,if_neg dy]
  cases d with
  | true =>
    obtain ⟨le,f⟩ := second rfl
    simp [update,decode,f,max_eq_right le]
  | false =>
    have lt := lex hm y x; unfold tsLt at lt
    rcases lt_trichotomy y x with less|eq|more
    · have lmax : max x (y+1) = x := max_eq_left less
      have copies : y/m = x/m ∧ y%m+1 < x%m+1 ∨ x/m = y/m+1 := by omega
      simp only [Bool.false_eq_true,↓reduceIte,update,lmax,max_eq_left less.le,ite_self,decode]
      split_ifs <;> first | rfl | omega
    · subst y
      cases b
      · simp [update,decode]
      · have rest := Nat.mod_lt x hm
        simp only [update,if_true,max_self,max_eq_right (Nat.le_succ x),bump hm]
        simp [decode]; split_ifs <;> first | rfl | omega
    · have f : b = false := by cases b; rfl; exact False.elim (more.not_ge (first rfl).1)
      have notCopy : ¬(y/m = x/m ∧ y%m+1 < x%m+1) := by omega
      have diff : x/m ≠ y/m+1 := by omega
      simp [f,update,decode,max_eq_right more.le,diff,show ¬ (y/m = x/m ∧ y%m < x%m) by omega]

theorem Grid.couple (g : Grid a ω T r J) (hr : 0 < r) (ht : 0 < T) (s) (hs : s ≤ J*T) :
    run (clockδ (3*r)) (clockInit a) ω s = fun b => decode (3*r) (state a ω s b) := by
  have hm : 0 < 3*r := by omega
  induction s with
  | zero => funext b; by_cases e : b = a <;> simp [run,state,clockInit,seed,decode,e]
  | succ s ih =>
    let p := ω s; let z := state a ω s
    have h : Good a z := runInvariant closed (start a) ω s
    have within (i j) : (z i).2 ≤ (z j).2 + 3*r := by
      have low : (z a).2 < (z j).2 + 2*r := g.narrow hr ht hs j
      have := h.top i; omega
    have role (i j) (ne : i ≠ j) (is : (z i).1 = true) : (z j).2 ≤ (z i).2 ∧ (z j).1 = false := by
      rw [(h.role i).mp is] at ne ⊢
      exact ⟨h.top j,by simpa using mt (h.role j).mp ne.symm⟩
    have eq := pair hm _ _ _ _ (role _ _ p.property) (role _ _ p.property.symm) (within _ _) (within _ _)
    rw [run,ih (by omega)]; funext b
    change step _ (fun i => decode (3*r) (z i)) p b = decode (3*r) (tick z p b)
    simp only [tick,step,eq]; split_ifs <;> rfl

end PopRAM.Fine

set_option autoImplicit false
namespace PopRAM.Fine
open Drift
variable {n : ℕ} {a : Fin n} {ω : ℕ → Pair n} {T r J : ℕ}

structure First (a : Fin n) (ω : ℕ → Pair n) (k s : ℕ) : Prop where
  atTime : level a ω s = k
  before : ∀ u < s, level a ω u < k

private theorem reach {k t : ℕ} (hi : k ≤ level a ω t) : ∃ s ≤ t, First a ω k s := by
  have p : ∃ s, k ≤ level a ω s := ⟨t,hi⟩
  have below (u) (h : u < Nat.find p) : level a ω u < k := lt_of_not_ge (Nat.find_min p h)
  refine ⟨Nat.find p,Nat.find_min' p hi,le_antisymm ?_ (Nat.find_spec p),below⟩
  cases e : Nat.find p with
  | zero => exact Nat.zero_le _
  | succ i =>
    have lt := below i (by omega)
    exact (limit (runInvariant closed (start a) ω i) (ω i)).trans lt

private theorem exactTime (h : Grid a ω T r J) (hr : 0 < r) (ht : 0 < T) {s t}
    (endTime : s ≤ J*T) (f : First a ω (t*(3*r)) s) : roundTime (3*r) a t ω = s := by
  have hm : 0 < 3*r := by omega
  have eq (u) (hu : u ≤ J*T) : roundOf (run (clockδ (3*r)) (clockInit a) ω u a) = some (level a ω u/(3*r)) := by
    rw [h.couple hr ht u hu]; rfl
  unfold roundTime; apply le_antisymm
  · refine iInf_le_of_le s (iInf_le_of_le ?_ le_rfl)
    rw [eq _ endTime,f.atTime,Nat.mul_div_cancel _ hm]
  · apply le_iInf; intro u; apply le_iInf; intro visit
    suffices s ≤ u by exact_mod_cast this
    by_contra! lt
    rw [eq _ (lt.le.trans endTime),Option.some.injEq] at visit
    have e := (Nat.div_lt_iff_lt_mul hm).mpr (f.before u lt)
    omega

abbrev span (r : ℕ) := 2*(3*r)+1

private theorem triple (h : Grid a ω T r J) (j) (le : j+3 ≤ J) :
    level a ω ((j+3)*T) < level a ω (j*T) + 3*r := by
  have h0 := (h.next (show j < J by omega)).1
  have h1 := (h.next (show j+1 < J by omega)).1
  have h2 := (h.next (show j+2 < J by omega)).1
  rw [show j+1+1=j+2 by omega] at h1
  rw [show j+2+1=j+3 by omega] at h2
  omega

structure Witness (a : Fin n) (ω : ℕ → Pair n) (T r t s₀ s₁ s : ℕ) : Prop where
  beginRound : roundTime (3*r) a t ω = s₀
  nextRound : roundTime (3*r) a (t+1) ω = s₁
  upper : s₁ ≤ s₀ + span r*T
  start : s₀ ≤ s
  stop : s+T ≤ s₁
  common : ∀ u, s ≤ u → u ≤ s+T → ∀ b, roundOf (run (clockδ (3*r)) (clockInit a) ω u b) = some t

theorem Grid.interval (h : Grid a ω T r J) (hn : 2 ≤ n) (hr : 0 < r) (ht : 0 < T)
    (t) (fit : span r*(t+1) ≤ J) : ∃ s₀ s₁ s, Witness a ω T r t s₀ s₁ s := by
  have hm : 0 < 3*r := by omega
  rw [Nat.mul_succ] at fit
  have adj : 2*(t*(3*r)) ≤ span r*t := by unfold span; nlinarith
  have step0 := h.stride hn 0 (t*(3*r)) (by omega)
  rw [zero_add] at step0
  have hits : t*(3*r) ≤ level a ω ((span r*t)*T) :=
    (Nat.le_add_left _ _).trans (step0.trans (mono _ _ _ (Nat.mul_le_mul_right T adj)))
  obtain ⟨s₀,le,f⟩ := reach hits
  let j := s₀/T
  have low : j*T ≤ s₀ := Nat.div_mul_le_self _ _
  have high : s₀ ≤ (j+1)*T := ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self (s₀/T))).le
  have cap : j + span r ≤ J := (Nat.add_le_add_right (Nat.le_of_mul_le_mul_right (low.trans le) ht) _).trans fit
  have cap3 : j+3 ≤ J := by unfold span at cap; omega
  have next := h.stride hn (j+1) (3*r) (by unfold span at cap; omega)
  have above : t*(3*r) ≤ level a ω ((j+1)*T) := f.atTime.ge.trans (mono _ _ _ high)
  have enough : (t+1)*(3*r) ≤ level a ω ((j+span r)*T) := by
    rw [Nat.succ_mul,show j+span r = j+1+2*(3*r) by unfold span; omega]
    exact (Nat.add_le_add_right above _).trans next
  obtain ⟨s₁,bound,k⟩ := reach enough
  have before : level a ω ((j+3)*T) < (t+1)*(3*r) := by
    rw [Nat.succ_mul t]; exact (triple h j cap3).trans_le (Nat.add_le_add_right ((mono _ _ _ low).trans f.atTime.le) _)
  have later : (j+3)*T < s₁ := by
    by_contra! bad; exact before.not_ge (k.atTime.ge.trans (mono _ _ _ bad))
  refine ⟨s₀,s₁,(j+2)*T,exactTime h hr ht (le.trans (Nat.mul_le_mul_right T (by omega))) f,
    exactTime h hr ht (bound.trans (Nat.mul_le_mul_right T cap)) k,?_,?_,?_,?_⟩
  · rw [Nat.add_mul] at bound; omega
  · exact high.trans (Nat.mul_le_mul_right T (by omega))
  · rw [←Nat.succ_mul]; exact later.le
  intro u lo hi b
  rw [←Nat.succ_mul] at hi
  rw [h.couple hr ht u (hi.trans (Nat.mul_le_mul_right T cap3))]
  apply congrArg some; apply divEq hm
  · exact above.trans (((h.next (show j+1 < J by omega)).2 b).trans (mono _ _ b lo))
  · exact (runInvariant closed (start a) ω u).top b |>.trans_lt ((mono _ _ _ hi).trans_lt before)

end PopRAM.Fine

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Fine
open Drift
variable {n T r J : ℕ}

theorem fail (hn : 2 ≤ n) (a : Fin n) (B : ℝ)
    (lo : 2*(B+2)*n*Real.log n ≤ T) (hi : (T:ℝ)*(4/(n:ℝ)) ≤ Real.log n*(r-B-1)) :
    (sched n).real {ω | ¬Grid a ω T r J} ≤ J*(2*Real.exp (Real.log n * (-B))) := by
  let E := event epidemicδ (spark a) {z | ¬∀ b, z b = true} T
  let U := event update (seed a) {z | r ≤ (z a).2} T
  let bad := fun j => shiftBy (j*T) ⁻¹' (E ∪ U)
  have inst := probability hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have one : Infection.k (spark a) = 1 := by
    have e : Infection.infected (spark a) = {a} := by ext; simp [Infection.infected,spark]
    simp [Infection.k,e]
  have eb : (sched n).real E ≤ Real.exp (Real.log n * (-B)) := by
    apply (Infection.late hn (spark a) one T).trans
    have e : (T:ℝ) * (-1/(2*(n:ℝ))) ≤ -(B+2)*Real.log n := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
    have ex : (n:ℝ)^2 = Real.exp (Real.log n * 2) := by rw [mul_two,Real.exp_add,Real.exp_log np,sq]
    rw [ex,←Real.exp_add,Real.exp_le_exp]; linarith
  have ub : (sched n).real U ≤ Real.exp (Real.log n * (-B)) := by
    apply (fast hn a r T).trans
    have eq : (n:ℝ)/(n:ℝ)^r = Real.exp (Real.log n - r*Real.log n) := by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log np]
    rw [eq,←Real.exp_add,Real.exp_le_exp]; linarith
  have bm (j) : (sched n).real (bad j) ≤ 2*Real.exp (Real.log n * (-B)) := by
    unfold bad; rw [shiftProb hn _ ((measurableEvent ..).union (measurableEvent ..)),two_mul]
    exact (measureReal_union_le E U).trans (add_le_add eb ub)
  apply le_trans (measureReal_mono (μ := sched n) (s₂ := ⋃ j ∈ Finset.range J, bad j) ?_ (measure_ne_top _ _))
  · apply (measureReal_biUnion_finset_le _ bad).trans
    simpa using Finset.sum_le_sum (s := Finset.range J) (fun j _ => bm j)
  intro ω no; by_contra miss; apply no
  intro j hj
  have both : shiftBy (j*T) ω ∉ E ∪ U := fun e => miss (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,e⟩)
  rw [Set.mem_union,not_or] at both
  exact ⟨not_not.mp both.1,lt_of_not_ge both.2⟩

theorem budget (hn : 2 ≤ n) (a : Fin n) (A : ℕ) (η : ℝ) (cap : 2*span r ≤ n)
    (lo : 2*(η+A+1+2)*n*Real.log n ≤ T) (hi : (T:ℝ)*(4/(n:ℝ)) ≤ Real.log n*(r-(η+A+1)-1)) :
    (sched n).real {ω | ¬Grid a ω T r (span r*n^A)} ≤ (n:ℝ)^(-η) := by
  apply (fail hn a _ lo hi).trans
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have h : (2:ℝ)*span r ≤ n := by exact_mod_cast cap
  rw [Nat.cast_mul,Nat.cast_pow,show (span r:ℝ)*n^A*(2*Real.exp (Real.log n*(-(η+A+1)))) =
      (2*span r)*(n^A*Real.exp (Real.log n*(-(η+A+1)))) by ring]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  have e : (n:ℝ)^A = Real.exp (A*Real.log n) := by rw [Real.exp_nat_mul,Real.exp_log np]
  rw [e,Real.rpow_def_of_pos np,←Real.exp_add]
  conv_lhs => lhs; rw [←Real.exp_log np]
  rw [←Real.exp_add]; exact le_of_eq (by congr 1; ring)

end PopRAM.Fine

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Fine
open Drift

theorem finish (a c η : ℝ) (ha : 0 < a) (hc : 0 < c) (hη : 0 < η) :
    ∃ m : ℕ, ∃ D : ℝ, 1 ≤ m ∧ 0 < D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a₀ : Fin n,
      sched n {ω | ¬ ∀ t : ℕ, (t : ℝ) < (n : ℝ) ^ a →
          ∃ s₀ s₁ : ℕ, roundTime m a₀ t ω = s₀ ∧ roundTime m a₀ (t + 1) ω = s₁ ∧
            ((s₁ : ℝ) - s₀ ≤ D * n * Real.logb 2 n) ∧
            ∃ s : ℕ, s₀ ≤ s ∧ (s : ℝ) + c * n * Real.logb 2 n ≤ s₁ ∧
              ∀ u : ℕ, s ≤ u → (u : ℝ) ≤ s + c * n * Real.logb 2 n →
                ∀ b, roundOf (run (clockδ m) (clockInit a₀) ω u b) = some t}
        ≤ whpBound n η := by
  obtain ⟨A,hA⟩ := exists_nat_gt a
  let B := η+A+1
  let K := c + 2*(B+2)*Real.log 2
  have log2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have bp : 0 < B := by unfold B; positivity
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨r,large⟩ := exists_nat_gt (B+1+4*(K+1)/Real.log 2)
  have hr : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) large)
  have sp : 0 < span r := by unfold span; omega
  refine ⟨3*r,span r*(K+1),by omega,by positivity,2*span r,?_⟩
  intro n cap b
  have hn : 2 ≤ n := by omega
  have inst := probability hn
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have ln := Real.log_le_log (by norm_num : (0:ℝ)<2) n2
  have lg : 1 ≤ Real.logb 2 n := (one_le_div log2).mpr ln
  have unit := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ n by linarith) lg
  have L : 0 < Real.logb 2 n := by linarith
  let T := ⌈K*n*Real.logb 2 n⌉₊
  have low : K*n*Real.logb 2 n ≤ T := Nat.le_ceil _
  have high : (T:ℝ) ≤ (K+1)*n*Real.logb 2 n := by
    have up := Nat.ceil_lt_add_one (show 0 ≤ K*n*Real.logb 2 n by positivity)
    unfold T; linarith
  have ht : 0 < T := by exact_mod_cast (show (0:ℝ) < T from lt_of_lt_of_le (by positivity) low)
  have req : c*n*Real.logb 2 n ≤ T := by
    apply le_trans _ low; gcongr; unfold K; exact le_add_of_nonneg_right (by positivity)
  have lo : 2*(B+2)*n*Real.log n ≤ T := by
    apply le_trans _ low
    rw [show 2*(B+2)*n*Real.log n = 2*(B+2)*Real.log 2*n*Real.logb 2 n by rw [Real.logb]; field_simp]
    gcongr; unfold K; linarith
  have hi : (T:ℝ)*(4/n) ≤ Real.log n*(r-B-1) := by
    apply (mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ 4/(n:ℝ))).trans
    rw [show (K+1)*n*Real.logb 2 n*(4/n) = Real.log n*(4*(K+1)/Real.log 2) by rw [Real.logb]; field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg np.le _)).mpr
  refine le_trans (measureReal_mono ?_) (budget hn b A η cap lo hi)
  intro ω bad g
  apply bad; intro t small
  have lt : t < n^A := by
    have eq : (n:ℝ)^a ≤ (n:ℝ)^(A:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hA.le
    rw [Real.rpow_natCast] at eq; exact_mod_cast small.trans_le eq
  obtain ⟨s₀,s₁,s,f⟩ := Grid.interval g hn hr ht t (Nat.mul_le_mul_left _ lt)
  refine ⟨s₀,s₁,f.beginRound,f.nextRound,?_,s,f.start,?_,?_⟩
  · have ub : (s₁:ℝ) ≤ s₀ + span r*T := by exact_mod_cast f.upper
    have aux := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) (span r))
    linarith
  · have endTime : (s:ℝ)+T ≤ s₁ := by exact_mod_cast f.stop
    linarith
  · intro u first last
    exact f.common u first (by exact_mod_cast (show (u:ℝ) ≤ s+T by linarith))

end PopRAM.Fine

open PopRAM

theorem solution (a c η : ℝ) (ha : 0 < a) (hc : 0 < c) (hη : 0 < η) :
    ∃ m : ℕ, ∃ D : ℝ, 1 ≤ m ∧ 0 < D ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a₀ : Fin n,
      sched n {ω | ¬ ∀ t : ℕ, (t : ℝ) < (n : ℝ) ^ a →
          ∃ s₀ s₁ : ℕ, roundTime m a₀ t ω = s₀ ∧ roundTime m a₀ (t + 1) ω = s₁ ∧
            ((s₁ : ℝ) - s₀ ≤ D * n * Real.logb 2 n) ∧
            ∃ s : ℕ, s₀ ≤ s ∧ (s : ℝ) + c * n * Real.logb 2 n ≤ s₁ ∧
              ∀ u : ℕ, s ≤ u → (u : ℝ) ≤ s + c * n * Real.logb 2 n →
                ∀ b, roundOf (run (clockδ m) (clockInit a₀) ω u b) = some t}
        ≤ whpBound n η := Fine.finish a c η ha hc hη
