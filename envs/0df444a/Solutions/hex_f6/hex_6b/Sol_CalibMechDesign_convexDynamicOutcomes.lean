-- Prove2me | solution 1 for CalibMechDesign.convexDynamicOutcomes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:10:48.161271+00:00
-- url     : https://prove2.me/submissions/76a9fb71-690b-4bed-bec8-026bf88c846b

import Theorems.hex_a9.hex_b6.Thm_CalibMechDesign_firstRecordContinuationPayoff
import Theorems.hex_e1.hex_c4.Thm_CalibMechDesign_outsideAveragePayoff
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem playMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st (t+1) {(s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} =
      playLaw ρ f a0 φ st t {(s,h)} * stepLaw f a0 φ st t (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype]
  rw [sum_eq_single (s,h)]
  · rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = {r} := by
      ext r'; simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,true_and]
      constructor
      · intro eq; simpa using congrFun eq (Fin.last t)
      · rintro rfl; rfl
    rw [he,mul_comm]
  · rintro ⟨s',h'⟩ _ hn
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s',Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r' hr
      change (s', Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r') = (s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r) at hr
      have he := congrArg (fun x : S × (Fin (t+1) → Rec Θ M A) => (x.1,Fin.init x.2)) hr
      exact hn (by simpa using he)
    simp [he]
  · simp

private theorem restart {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ ρ' : Measure S) (f : Θ → ℝ) (a0 : A) (ψ φ : DynMech S M A) (σ σ' : AgentStrategy Θ M A)
    (r : Rec Θ M A) (c : ℝ≥0∞)
    (h0 : ∀ s, playLaw ρ f a0 ψ σ 1 {(s,fun _ => r)} = c * ρ' {s})
    (hstep : ∀ t s (h : Fin t → Rec Θ M A),
      stepLaw f a0 ψ σ (t+1) (s,Fin.cons r h) = stepLaw f a0 φ σ' t (s,h)) :
    ∀ t s (h : Fin t → Rec Θ M A),
      playLaw ρ f a0 ψ σ (t+1) {(s,Fin.cons r h)} = c * playLaw ρ' f a0 φ σ' t {(s,h)} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  intro t; induction t with
  | zero =>
    intro s h; have he : Fin.cons r h = (fun _ => r) := by funext i; fin_cases i; rfl
    rw [he,h0,playLaw,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    congr 2; ext x; simp [funext_iff]
  | succ t ih =>
    intro s h
    have he : Fin.cons r h = Fin.snoc (α := fun _ : Fin (t+2) => Rec Θ M A) (Fin.cons r (Fin.init h)) (h (Fin.last t)) := by
      calc
        _ = Fin.cons r (Fin.snoc (Fin.init h) (h (Fin.last t))) := by rw [Fin.snoc_init_self]
        _ = _ := Fin.cons_snoc_eq_snoc_cons .. 
    conv_lhs => rw [he]
    conv_rhs => rw [← Fin.snoc_init_self h]
    rw [playMass,playMass,ih,hstep,mul_assoc]

private theorem stepPoint {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) (m : M ⊕ Unit) (a : A) :
    stepLaw f a0 φ st t (s,h) {(θ,m,a)} = ENNReal.ofReal (f θ) *
      m.elim (fun j => ENNReal.ofReal (st.p t (h,θ)) * ((st.σ t (h,θ)) {j} * φ.κ t (s,pubHist h,j) {a}))
        (fun _ => if a = a0 then ENNReal.ofReal (1-st.p t (h,θ)) else 0) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply, Set.mem_singleton_iff,Prod.mk.injEq,Pi.one_apply]
  have he (j : Θ) (b : M) : (fun v : A => (j,Sum.inl b,v)) ⁻¹' {(θ,m,a)} =
      if j = θ ∧ Sum.inl b = m then {a} else ∅ := by
    by_cases h : j = θ ∧ Sum.inl b = m
    · rw [if_pos h]; ext v; simp [h.1,h.2]
    · rw [if_neg h]; apply Set.eq_empty_iff_forall_notMem.mpr; intro v hv
      change (j,Sum.inl b,v) = (θ,m,a) at hv
      exact h ⟨congrArg Prod.fst hv,congrArg (fun x : Rec Θ M A => x.2.1) hv⟩
  simp_rw [he]
  rw [sum_eq_single θ]
  · simp only [true_and,eq_self_iff_true]
    cases m with
    | inl m =>
      simp only [Sum.inl.injEq,Sum.inr_ne_inl,false_and,if_false,mul_zero,add_zero,Sum.elim_inl]
      rw [sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
    | inr j =>
      cases j
      simp only [Sum.inl_ne_inr,if_false,measure_empty,zero_mul,sum_const_zero,mul_zero,zero_add,Sum.elim_inr]
      by_cases h : a = a0
      · simp [h]
      · simp [h,Ne.symm h]
  · intro j _ hj
    simp [hj]
  · simp

private noncomputable def initialBranch {Θ A : Type*} (d : A → Bool) (j : Θ ⊕ Unit) (a : A) : Option Bool :=
  j.elim (fun _ => some (d a)) (fun _ => none)

private noncomputable def branchMechanism {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (enc : Bool → A) (d : A → Bool) (γ : Ω → Bool → ℝ) (φ : Option Bool → DynMech Ω Θ A) :
    DynMech Ω Θ A where
  κ t := by
    have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    cases t with
    | zero => exact Kernel.ofFunOfCountable (fun x => ∑ b, ENNReal.ofReal (γ x.1 b) • Measure.dirac (enc b))
    | succ n => exact Kernel.ofFunOfCountable (fun x => (φ (initialBranch d (x.2.1 0).1 (x.2.1 0).2)).κ n (x.1,Fin.tail x.2.1,x.2.2))

private noncomputable def tailStrategy {Θ A : Type*} [Fintype Θ] [Fintype A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (σ : AgentStrategy Θ Θ A) (r : Rec Θ Θ A) : AgentStrategy Θ Θ A where
  p t x := σ.p (t+1) (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r x.1,x.2)
  σ t := by
    have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    exact (σ.σ (t+1)).comap (fun x => (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r x.1,x.2)) Measurable.of_discrete

private theorem tailValid {Θ A : Type*} [Fintype Θ] [Fintype A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (σ : AgentStrategy Θ Θ A) (hs : σ.IsValid) (r : Rec Θ Θ A) : (tailStrategy σ r).IsValid := by
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  intro t; have : IsMarkovKernel (σ.σ (t+1)) := (hs _).2.2
  exact ⟨Measurable.of_discrete,fun x => (hs _).2.1 _, by dsimp [tailStrategy]; infer_instance⟩

private noncomputable def enterBranches {Θ A : Type*} [Fintype Θ] [Fintype A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (τ : Rec Θ Θ A → AgentStrategy Θ Θ A) : AgentStrategy Θ Θ A where
  p t := match t with
    | 0 => fun _ => 1
    | k+1 => fun x => (τ (x.1 0)).p k (Fin.tail x.1,x.2)
  σ t := by
    have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
    cases t with
    | zero => exact Kernel.deterministic Prod.snd measurable_snd
    | succ k => exact Kernel.ofFunOfCountable (fun x => (τ (x.1 0)).σ k (Fin.tail x.1,x.2))

private theorem enterValid {Θ A : Type*} [Fintype Θ] [Fintype A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (τ : Rec Θ Θ A → AgentStrategy Θ Θ A) (hs : ∀ r, (τ r).IsValid) : (enterBranches τ).IsValid := by
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  intro t; cases t with
  | zero => exact ⟨measurable_const,fun _ => by simp [enterBranches],by dsimp [enterBranches]; infer_instance⟩
  | succ k =>
    refine ⟨Measurable.of_discrete,fun x => (hs (x.1 0) k).2.1 _,?_⟩
    constructor; intro x; have : IsMarkovKernel ((τ (x.1 0)).σ k) := (hs _ _).2.2
    change IsProbabilityMeasure ((τ (x.1 0)).σ k _); infer_instance

private theorem tailEnter {Θ A : Type*} [Fintype Θ] [Fintype A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (τ : Rec Θ Θ A → AgentStrategy Θ Θ A) (r) : tailStrategy (enterBranches τ) r = τ r := by
  have hp : (tailStrategy (enterBranches τ) r).p = (τ r).p := by
    funext t x; change (τ (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r x.1 0)).p t (Fin.tail (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r x.1),x.2) = _; simp
  have hs : (tailStrategy (enterBranches τ) r).σ = (τ r).σ := by
    funext t; ext x B hB
    change (τ (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r x.1 0)).σ t (Fin.tail (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r x.1),x.2) B = _; simp
  cases h : tailStrategy (enterBranches τ) r; cases h' : τ r; rw [h,h'] at hp hs; cases hp; cases hs; rfl

private theorem branchPlay {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (enc : Bool → A) (d : A → Bool) (hd : ∀ b, d (enc b) = b)
    (w : Bool → ℝ) (hw : w ∈ stdSimplex ℝ Bool) (q : Option Bool → Ω → ℝ) (hq0 : q none = p)
    (hq : ∀ b, q b ∈ stdSimplex ℝ Ω) (γ : Ω → Bool → ℝ) (hγ : ∀ ω, γ ω ∈ stdSimplex ℝ Bool)
    (hjoint : ∀ ω b, p ω * γ ω b = w b * q (some b) ω)
    (φ : Option Bool → DynMech Ω Θ A) (hφ : ∀ b, (φ b).IsMarkov)
    (σ : AgentStrategy Θ Θ A) (hσ : σ.IsValid) :
    let ψ := branchMechanism enc d γ φ
    let br (r : Rec Θ Θ A) := initialBranch d r.2.1 r.2.2
    ψ.IsMarkov ∧ ∃ (c : Rec Θ Θ A → ℝ) (y : ℝ), c ∈ stdSimplex ℝ (Rec Θ Θ A) ∧ y ∈ Set.Icc (0:ℝ) 1 ∧
      ((∀ x, σ.p 0 x = 1) → y = 1) ∧
      (∀ U : Option Bool → ℝ, ∑ r, c r * U (br r) = y * ∑ b, w b * U (some b) + (1-y) * U none) ∧
      ∀ (r : Rec Θ Θ A) (t : ℕ) (ω : Ω) (h : Fin t → Rec Θ Θ A), playLaw (priorMeasure p) f a0 ψ σ (t+1) {(ω,Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r h)} =
        ENNReal.ofReal (c r) * playLaw (priorMeasure (q (br r))) f a0 (φ (br r)) (tailStrategy σ r) t {(ω,h)} := by
  classical
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  intro ψ br
  have hψ : ψ.IsMarkov := by
    intro t; cases t with
    | zero =>
      constructor; intro x; constructor
      change (∑ b, ENNReal.ofReal (γ x.1 b) • Measure.dirac (enc b)) Set.univ = 1
      simp [← ENNReal.ofReal_add ((hγ x.1).1 true) ((hγ x.1).1 false),show γ x.1 true + γ x.1 false = 1 by simpa using (hγ x.1).2]
    | succ t =>
      constructor; intro x; have : IsMarkovKernel ((φ (initialBranch d (x.2.1 0).1 (x.2.1 0).2)).κ t) := hφ _ _
      change IsProbabilityMeasure ((φ _).κ t _); infer_instance
  let empty : Fin 0 → Rec Θ Θ A := Fin.elim0
  let z (t : Θ) := σ.p 0 (empty,t)
  let mprob (t m : Θ) := ((σ.σ 0 (empty,t)) {m}).toReal
  let g (a : A) := if enc (d a) = a then w (d a) else 0
  let c (r : Rec Θ Θ A) := f r.1 * (r.2.1.elim (fun m => z r.1 * (mprob r.1 m * g r.2.2))
      (fun _ => if r.2.2 = a0 then 1 - z r.1 else 0))
  let y := ∑ θ, f θ * z θ
  have hz t : z t ∈ Set.Icc (0:ℝ) 1 := (hσ _).2.1 _
  have hm t : mprob t ∈ stdSimplex ℝ Θ := by
    have : IsMarkovKernel (σ.σ 0) := (hσ 0).2.2
    exact ⟨fun _ => ENNReal.toReal_nonneg, by simp [mprob,← ENNReal.toReal_sum (fun m _ => measure_ne_top (σ.σ 0 (empty,t)) {m})]⟩
  have hg a : 0 ≤ g a := by dsimp [g]; split_ifs <;> first | exact hw.1 _ | rfl
  have hc r : 0 ≤ c r := by
    rcases r with ⟨θ,m,a⟩; apply mul_nonneg (hf.1 _); cases m with
    | inl m => exact mul_nonneg (hz _).1 (mul_nonneg ((hm _).1 _) (hg _))
    | inr _ => by_cases h : a = a0 <;> simp [h,z,(hz θ).2] at *
  have hdist (U : Option Bool → ℝ) : ∑ a, g a * U (some (d a)) = ∑ b, w b * U (some b) := by
    have e a : g a * U (some (d a)) = ∑ b, if enc b = a then w b * U (some b) else 0 := by
      by_cases h : enc (d a) = a
      · rw [sum_eq_single (d a)]
        · simp [g,h]
        · intro b _ hn; apply if_neg; intro hb; exact hn (by rw [← hb,hd])
        · simp
      · have hh b : enc b ≠ a := fun e => h (by rw [← e,hd])
        simp [g,h,hh]
    simp_rw [e]; rw [sum_comm]; simp
  have he (U : Option Bool → ℝ) :
      ∑ r, c r * U (br r) = y * ∑ b, w b * U (some b) + (1-y) * U none := by
    change (∑ r : Θ × (Θ ⊕ Unit) × A, c r * U (br r)) = _
    simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,c,br,initialBranch,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    have ha (t m) : (∑ a, f t * (z t * (mprob t m * g a)) * U (some (d a))) =
        f t * z t * mprob t m * ∑ b, w b * U (some b) := by rw [← hdist,mul_sum]; apply sum_congr rfl; intro a _; ring
    simp only [ha,← sum_mul,← mul_sum,fun t => (hm t).2,mul_one,mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq',mem_univ,if_true,
      sum_add_distrib]
    dsimp [y]; simp only [mul_sub,mul_one,sum_sub_distrib,hf.2]
  have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨sum_nonneg (fun t _ => mul_nonneg (hf.1 t) (hz t).1),
    (sum_le_sum (fun t _ => mul_le_of_le_one_right (hf.1 t) (hz t).2)).trans hf.2.le⟩
  refine ⟨hψ,c,y,⟨hc,by simpa [show w true + w false = 1 by simpa using hw.2] using he (fun _ => 1)⟩,hy,fun h => by simp [y,z,h,hf.2],he,?_⟩
  intro r
  apply restart
  · intro s
    have hprior (p' : Ω → ℝ) : priorMeasure p' {s} = ENNReal.ofReal (p' s) := by
      simp [priorMeasure,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]
    have hbase : playLaw (priorMeasure p) f a0 ψ σ 0 {(s,empty)} = ENNReal.ofReal (p s) := by
      rw [playLaw,Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      simpa [Set.preimage,funext_iff] using hprior p
    have he0 : (fun _ : Fin 1 => r) = Fin.snoc (α := fun _ : Fin 1 => Rec Θ Θ A) empty r := by funext i; fin_cases i; rfl
    rw [he0,playMass,hbase,hprior]
    rcases r with ⟨θ,m,a⟩
    rw [stepPoint]; cases m with
    | inr j =>
      by_cases h : a = a0 <;> simp [c,br,initialBranch,h,hq0,z,ENNReal.ofReal_mul (hf.1 _),mul_comm]
    | inl m =>
      have : IsMarkovKernel (σ.σ 0) := (hσ 0).2.2
      have hfirst : ψ.κ 0 (s,pubHist empty,m) {a} = if enc (d a) = a then ENNReal.ofReal (γ s (d a)) else 0 := by
        change (∑ b, ENNReal.ofReal (γ s b) • Measure.dirac (enc b)) {a} = _
        simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
        by_cases h : enc (d a) = a
        · rw [if_pos h,sum_eq_single (d a),if_pos h]
          · intro b _ hn; apply if_neg; intro e; exact hn (by rw [← e,hd])
          · simp
        · have hh b : enc b ≠ a := fun e => h (by rw [← e,hd])
          simp [h,hh]
      have hj := congrArg ENNReal.ofReal (hjoint s (d a))
      simp only [ENNReal.ofReal_mul (hp.1 s),ENNReal.ofReal_mul (hw.1 _)] at hj
      by_cases ha : enc (d a) = a
      · simp only [hfirst,ha,if_pos,c,br,initialBranch,Sum.elim_inl,g,z,mprob,
          ENNReal.ofReal_mul (hf.1 _),ENNReal.ofReal_mul (hz _).1,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        calc
          _ = ENNReal.ofReal (p s) * ENNReal.ofReal (γ s (d a)) *
              (ENNReal.ofReal (f θ) * (ENNReal.ofReal (σ.p 0 (empty,θ)) * (σ.σ 0 (empty,θ)) {m})) := by ring
          _ = _ := by rw [hj]; ring
      · simp [hfirst,ha,c,br,initialBranch,g]
  · intro t s h
    unfold stepLaw
    have hpub : pubHist (Fin.cons (α := fun _ : Fin (t+1) => Rec Θ Θ A) r h) = Fin.cons (α := fun _ : Fin (t+1) => (Θ ⊕ Unit) × A) r.2 (pubHist h) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [pubHist]
    simp [ψ,branchMechanism,tailStrategy,Kernel.ofFunOfCountable,Kernel.comap_apply,br,hpub]

private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]


open Filter Topology
private theorem utilityTest {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (u : A → Θ → Ω → ℝ) (a0 : A) (φ : DynMech Ω Θ A)
    (v : A → Θ → Ω → ℝ) :
    DynImplements ρ f u a0 φ v ↔ φ.IsMarkov ∧ ∃ st : AgentStrategy Θ Θ A, st.IsValid ∧
      (∀ g : A → Θ → Ω → ℝ, Tendsto (fun T => avgPayoff ρ f a0 g φ st T) atTop
        (𝓝 (∑ ω, ∑ t, ∑ a, v a t ω * g a t ω))) ∧
      ∀ st' : AgentStrategy Θ Θ A, st'.IsValid →
        limsup (fun T => avgPayoff ρ f a0 u φ st' T) atTop ≤ ∑ ω, ∑ t, ∑ a, v a t ω * u a t ω := by
  classical
  constructor
  · rintro ⟨hφ,st,hbr,ho⟩
    have hv (g : A → Θ → Ω → ℝ) : Tendsto (fun T => avgPayoff ρ f a0 g φ st T) atTop
        (𝓝 (∑ ω, ∑ t, ∑ a, v a t ω * g a t ω)) := by
      simp_rw [payoffOccupationIdentity ρ f hf a0 g φ hφ st hbr.1]
      exact tendsto_finsetSum _ fun ω _ => tendsto_finsetSum _ fun t _ => tendsto_finsetSum _ fun a _ => (ho a t ω).mul_const _
    exact ⟨hφ,st,hbr.1,hv,fun σ hs => (hbr.2 σ hs).trans_eq (hv u).liminf_eq⟩
  · rintro ⟨hφ,st,hs,hv,hu⟩
    refine ⟨hφ,st,⟨hs,fun σ h => (hu σ h).trans_eq (hv u).liminf_eq.symm⟩,?_⟩
    intro a t ω
    have h := hv (fun a' t' ω' => if a' = a ∧ t' = t ∧ ω' = ω then 1 else 0)
    simpa [payoffOccupationIdentity ρ f hf a0 _ φ hφ st hs,mul_ite,ite_and,sum_ite_irrel] using h

private theorem weightedLimsup {R : Type*} [Fintype R] (c : R → ℝ) (hc : c ∈ stdSimplex ℝ R)
    (X : ℕ → ℝ) (Y : R → ℕ → ℝ) (J : R → ℝ) (C : ℝ)
    (hX : ∀ n, |X n| ≤ C) (hY : ∀ r n, |Y r n| ≤ C)
    (he : Tendsto (fun n => X (n+1) - ∑ r, c r * Y r n) atTop (𝓝 0))
    (hupper : ∀ r, limsup (Y r) atTop ≤ J r) :
    limsup X atTop ≤ ∑ r, c r * J r := by
  classical
  have below (F : ℕ → ℝ) (h : ∀ n, |F n| ≤ C) : atTop.IsBoundedUnder (· ≥ ·) F :=
    ⟨-C,show ∀ᶠ n : ℕ in atTop, -C ≤ F n from Eventually.of_forall fun n => (abs_le.mp (h n)).1⟩
  have above (F : ℕ → ℝ) (h : ∀ n, |F n| ≤ C) : atTop.IsBoundedUnder (· ≤ ·) F :=
    ⟨C,show ∀ᶠ n : ℕ in atTop, F n ≤ C from Eventually.of_forall fun n => (abs_le.mp (h n)).2⟩
  rw [← limsup_nat_add X 1]
  apply (limsup_le_iff' (below _ (fun n => hX (n+1))).isCoboundedUnder_le (above _ (fun n => hX (n+1)))).mpr
  intro z hz
  let δ := (z-(∑ r, c r * J r))/3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h1 : ∀ᶠ n in atTop, X (n+1) - ∑ r, c r * Y r n < δ := (tendsto_order.mp he).2 δ hδ
  have h2 : ∀ᶠ n in atTop, ∀ r, Y r n ≤ J r + δ := by
    apply eventually_all.mpr; intro r
    apply (limsup_le_iff' (below _ (hY r)).isCoboundedUnder_le (above _ (hY r))).mp (hupper r)
    linarith
  filter_upwards [h1,h2] with n he hu
  have h := sum_le_sum (s := univ) (fun r _ => mul_le_mul_of_nonneg_left (hu r) (hc.1 r))
  simp only [mul_add,sum_add_distrib,← sum_mul,hc.2,one_mul] at h
  dsimp [δ] at he h; linarith

open Filter Topology

section
variable {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]

private noncomputable def outsideMech (a0 : A) : DynMech Ω Θ A := ⟨fun _ => Kernel.const _ (Measure.dirac a0)⟩
private noncomputable def skip : AgentStrategy Θ Θ A := { truthful with p := fun _ _ => 0 }
private theorem skipValid : (skip : AgentStrategy Θ Θ A).IsValid :=
  fun _ => ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩,by dsimp [skip,truthful]; infer_instance⟩

private theorem priorProb (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) : IsProbabilityMeasure (priorMeasure p) := by
  constructor; simp [priorMeasure,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hp.1 ω),hp.2]

private theorem outsideLimit (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (g : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov)
    (σ : AgentStrategy Θ Θ A) (hσ : σ.IsValid)
    (h : (∀ t x, σ.p t x = 0) ∨ (∀ t x, φ.κ t x = Measure.dirac a0)) :
    Tendsto (fun T => avgPayoff (priorMeasure p) f a0 g φ σ T) atTop
      (𝓝 (∑ ω, p ω * ∑ t, f t * g a0 t ω)) := by
  classical
  have := priorProb p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  rw [outsideAveragePayoff _ f hf a0 g φ hφ σ hσ h T hT]
  have hm (ω) : priorMeasure p {ω} = ENNReal.ofReal (p ω) := by
    simp [priorMeasure,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]
  simp only [hm,ENNReal.toReal_ofReal (hp.1 _)]

private theorem avgBound (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (g : A → Θ → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ a t ω, |g a t ω| ≤ C)
    (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov) (σ : AgentStrategy Θ Θ A) (hσ : σ.IsValid) (T : ℕ) :
    |avgPayoff (priorMeasure p) f a0 g φ σ T| ≤ C := by
  classical
  have := priorProb p hp
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw (priorMeasure p) f a0 φ σ T
  have : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hσ T
  let V (x : Ω × (Fin T → Rec Θ Θ A)) := 1 / (T:ℝ) * ∑ i, g (x.2 i).2.2 (x.2 i).1 x.1
  have hb (x) : |V x| ≤ C := by
    by_cases ht : T = 0
    · simp [V,ht,hC]
    dsimp [V]; rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 / (T:ℝ))]
    calc
      _ ≤ 1 / (T:ℝ) * ∑ _ : Fin T, C := mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hg ..)) (by positivity)
      _ = _ := by simp [ht]
  change |∫ x, V x ∂P| ≤ C
  calc
    _ ≤ ∫ x, |V x| ∂P := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) V
    _ ≤ _ := by simpa using integral_mono (μ := P) Integrable.of_finite (integrable_const _) hb

private theorem branchGlue (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (enc : Bool → A) (d : A → Bool) (hd : ∀ b, d (enc b) = b)
    (w : Bool → ℝ) (hw : w ∈ stdSimplex ℝ Bool) (q : Option Bool → Ω → ℝ) (hq0 : q none = p)
    (hq : ∀ b, q b ∈ stdSimplex ℝ Ω) (γ : Ω → Bool → ℝ) (hγ : ∀ ω, γ ω ∈ stdSimplex ℝ Bool)
    (hjoint : ∀ ω b, p ω * γ ω b = w b * q (some b) ω)
    (v : Option Bool → A → Θ → Ω → ℝ) (φ : Option Bool → DynMech Ω Θ A)
    (hi : ∀ o, DynImplements (priorMeasure (q o)) f u a0 (φ o) (v o))
    (hIR : (∑ ω, ∑ t, ∑ a, v none a t ω * u a t ω) ≤
        ∑ b, w b * ∑ ω, ∑ t, ∑ a, v (some b) a t ω * u a t ω) :
    ∃ ψ : DynMech Ω Θ A, DynImplements (priorMeasure p) f u a0 ψ
      (fun a t ω => ∑ b, w b * v (some b) a t ω) := by
  classical
  have := priorProb p hp
  haveI (o : Option Bool) : IsProbabilityMeasure (priorMeasure (q o)) := priorProb _ (hq o)
  have hh (o) := (utilityTest _ f hf u a0 (φ o) (v o)).mp (hi o)
  choose st hs hv hu using fun o => (hh o).2
  let br (r : Rec Θ Θ A) := initialBranch d r.2.1 r.2.2
  let ψ := branchMechanism enc d γ φ
  let σ := enterBranches (fun r => st (br r))
  have hσ : σ.IsValid := enterValid _ (fun r => hs _)
  have hpnt := branchPlay p hp f hf a0 enc d hd w hw q hq0 hq γ hγ hjoint φ (fun o => (hh o).1)
  have hz := hpnt σ hσ
  have hψ : ψ.IsMarkov := hz.1
  refine ⟨ψ,(utilityTest _ f hf u a0 _ _).mpr ⟨hψ,σ,hσ,?_,?_⟩⟩
  · intro g
    obtain ⟨c,y,hc,hy,hy1,hdist,hm⟩ := hz.2
    have he := firstRecordContinuationPayoff _ f hf a0 ψ hψ σ hσ
      (fun r => priorMeasure (q (br r))) (fun r => priorProb _ (hq _))
      (fun r => φ (br r)) (fun r => (hh _).1) _ (fun r => tailValid σ hσ r) c hc.1 hm g
    let J (o) := ∑ ω, ∑ t, ∑ a, v o a t ω * g a t ω
    have hY r : Tendsto (fun n => avgPayoff (priorMeasure (q (br r))) f a0 g (φ (br r)) (tailStrategy σ r) n) atTop (𝓝 (J (br r))) := by
      rw [show tailStrategy σ r = st (br r) from tailEnter _ r]; exact hv _ g
    have hsum := tendsto_finsetSum univ (fun r _ => (hY r).const_mul (c r))
    have hd' := hdist J
    rw [hy1 (fun _ => rfl),one_mul,sub_self,zero_mul,add_zero] at hd'
    have hex : (∑ ω, ∑ t, ∑ a, (∑ b, w b * v (some b) a t ω) * g a t ω) = ∑ b, w b * J (some b) := by
      simp only [J,Fintype.sum_bool,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [hex,← hd']; simpa only [sub_add_cancel,zero_add] using he.add hsum
  · intro τ hτ
    obtain ⟨_,c,y,hc,hy,_,hdist,hm⟩ := hpnt τ hτ
    let J (o) := ∑ ω, ∑ t, ∑ a, v o a t ω * u a t ω
    obtain ⟨K,hK⟩ := (Set.finite_range (fun x : A × Θ × Ω => |u x.1 x.2.1 x.2.2|)).bddAbove
    have hb (a t ω) : |u a t ω| ≤ max 0 K := (hK ⟨(a,t,ω),rfl⟩).trans (le_max_right ..)
    have he := firstRecordContinuationPayoff _ f hf a0 ψ hψ τ hτ
      (fun r => priorMeasure (q (br r))) (fun r => priorProb _ (hq _))
      (fun r => φ (br r)) (fun r => (hh _).1) _ (fun r => tailValid τ hτ r) c hc.1 hm u
    have hh' := weightedLimsup c hc _ _ (fun r => J (br r)) (max 0 K)
      (avgBound p hp f hf a0 u _ (le_max_left ..) hb ψ hψ τ hτ)
      (fun r => avgBound _ (hq _) f hf a0 u _ (le_max_left ..) hb _ (hh _).1 _ (tailValid τ hτ r)) he
      (fun r => hu _ _ (tailValid τ hτ r))
    refine hh'.trans ?_
    change ∑ r, c r * J (br r) ≤ _
    rw [hdist J]
    have h := mul_le_mul_of_nonneg_left hIR (sub_nonneg.mpr hy.2)
    change (1-y)* J none ≤ (1-y) * ∑ b, w b * J (some b) at h
    calc
      _ ≤ ∑ b, w b * J (some b) := by linarith
      _ = _ := by simp only [J,Fintype.sum_bool,add_mul,sum_add_distrib,mul_sum,mul_assoc]
end
section
variable {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]

private noncomputable def outVec (p : Ω → ℝ) (f : Θ → ℝ) (a0 a : A) (t : Θ) (ω : Ω) :=
  if a = a0 then p ω * f t else 0

private theorem pairOut (p : Ω → ℝ) (f : Θ → ℝ) (a0 : A) (g : A → Θ → Ω → ℝ) :
    ∑ ω, ∑ t, ∑ a, outVec p f a0 a t ω * g a t ω = ∑ ω, p ω * ∑ t, f t * g a0 t ω := by
  classical
  simp [outVec,ite_mul,mul_sum,mul_assoc]

private theorem outImpl (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) :
    DynImplements (priorMeasure p) f u a0 (outsideMech a0) (outVec p f a0) := by
  have := priorProb p hp
  have hφ : (outsideMech (Ω := Ω) (Θ := Θ) a0).IsMarkov := by intro t; dsimp [outsideMech]; infer_instance
  apply (utilityTest _ _ hf ..).mpr
  refine ⟨hφ,skip,skipValid,fun g => ?_,fun τ hτ => ?_⟩
  · rw [pairOut]; exact outsideLimit p hp f hf a0 g _ hφ _ skipValid (.inl (fun _ _ => rfl))
  · rw [pairOut]; exact (outsideLimit p hp f hf a0 u _ hφ _ hτ (.inr (fun _ _ => rfl))).limsup_eq.le

private theorem implIR (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (φ : DynMech Ω Θ A) (v : A → Θ → Ω → ℝ)
    (hi : DynImplements (priorMeasure p) f u a0 φ v) :
    ∑ ω, p ω * ∑ t, f t * u a0 t ω ≤ ∑ ω, ∑ t, ∑ a, v a t ω * u a t ω := by
  have := priorProb p hp
  obtain ⟨hm,st,hs,hv,hu⟩ := (utilityTest _ f hf u a0 φ v).mp hi
  exact (outsideLimit p hp f hf a0 u _ hm _ skipValid (.inl (fun _ _ => rfl))).limsup_eq.ge.trans (hu skip skipValid)

private theorem singleVec [Subsingleton A] (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (φ : DynMech Ω Θ A) (v : A → Θ → Ω → ℝ)
    (hi : DynImplements (priorMeasure p) f u a0 φ v) : v = outVec p f a0 := by
  classical
  have := priorProb p hp
  obtain ⟨hm,st,hs,hv,hu⟩ := (utilityTest _ f hf u a0 φ v).mp hi
  have he (n x) : φ.κ n x = Measure.dirac a0 := by
    have : IsMarkovKernel (φ.κ n) := hm n
    apply Measure.ext_of_singleton; intro a
    rw [show ({a} : Set A) = Set.univ by ext z; simp [Subsingleton.elim z a]]
    simp
  funext a t ω
  let g (a' : A) (t' : Θ) (ω' : Ω) := if a' = a ∧ t' = t ∧ ω' = ω then (1:ℝ) else 0
  have h := tendsto_nhds_unique (hv g) (outsideLimit p hp f hf a0 g φ hm st hs (.inr he))
  rw [← pairOut] at h
  simpa [g,mul_ite,ite_and,sum_ite_irrel] using h
end

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (u : A → Θ → Ω → ℝ) (a0 : A) :
    Convex ℝ {z : (Ω → ℝ) × (A → Θ → Ω → ℝ) | z.1 ∈ stdSimplex ℝ Ω ∧
      ∃ φ : DynMech Ω Θ A, DynImplements (priorMeasure z.1) f u a0 φ z.2} := by
  classical
  rintro ⟨p0,v0⟩ ⟨hp0,φ0,hi0⟩ ⟨p1,v1⟩ ⟨hp1,φ1,hi1⟩ α β ha hb hab
  let p (ω) := α*p0 ω + β*p1 ω
  have hp : p ∈ stdSimplex ℝ Ω := ⟨fun ω => add_nonneg (mul_nonneg ha (hp0.1 _)) (mul_nonneg hb (hp1.1 _)),
    by simp only [p,sum_add_distrib,← mul_sum,hp0.2,hp1.2,mul_one,hab]⟩
  refine ⟨hp,?_⟩
  change ∃ φ, DynImplements (priorMeasure p) f u a0 φ (fun a t ω => α*v0 a t ω + β*v1 a t ω)
  cases subsingleton_or_nontrivial A with
  | inl h =>
    haveI := h
    rw [singleVec p0 hp0 f hf u a0 φ0 v0 hi0,singleVec p1 hp1 f hf u a0 φ1 v1 hi1]
    refine ⟨outsideMech a0,?_⟩
    convert outImpl p hp f hf u a0 using 1
    congr 1; funext a t ω; simp [outVec,p,Subsingleton.elim a a0]; ring
  | inr h =>
    obtain ⟨a1,h1⟩ := exists_ne a0
    let enc (b : Bool) := if b then a0 else a1
    let d (a : A) := decide (a = a0)
    have hd b : d (enc b) = b := by cases b <;> simp [enc,d,h1]
    let w (b : Bool) := if b then α else β
    have hw : w ∈ stdSimplex ℝ Bool := ⟨fun b => by cases b <;> simp [w,ha,hb],by simpa [w] using hab⟩
    let q : Option Bool → Ω → ℝ := fun o => o.elim p (fun b => if b then p0 else p1)
    let v : Option Bool → A → Θ → Ω → ℝ := fun o => o.elim (outVec p f a0) (fun b => if b then v0 else v1)
    let φ : Option Bool → DynMech Ω Θ A := fun o => o.elim (outsideMech a0) (fun b => if b then φ0 else φ1)
    have hq (o) : q o ∈ stdSimplex ℝ Ω := by rcases o with _|⟨_|_⟩ <;> first | exact hp | exact hp1 | exact hp0
    have hi (o) : DynImplements (priorMeasure (q o)) f u a0 (φ o) (v o) := by
      rcases o with _|⟨_|_⟩ <;> first | exact outImpl p hp f hf u a0 | exact hi1 | exact hi0
    have hmean (ω) : ∑ b, w b * q (some b) ω = p ω := by simp [p,q,w]
    let γ (ω : Ω) (j : Bool) := if p ω = 0 then w j else (w j * q (some j) ω) / p ω
    have hγ (ω) : γ ω ∈ stdSimplex ℝ Bool := by
      by_cases hz : p ω = 0
      · simpa [γ,hz] using hw
      · refine ⟨fun j => by simpa [γ,hz] using div_nonneg (mul_nonneg (hw.1 j) ((hq _).1 ω)) (hp.1 ω), ?_⟩
        simp only [γ,if_neg hz,← sum_div,hmean,div_self hz]
    have hm (ω j) : p ω * γ ω j = w j * q (some j) ω := by
      by_cases hz : p ω = 0
      · rw [hz,zero_mul]
        apply le_antisymm (mul_nonneg (hw.1 _) ((hq _).1 _))
        exact (single_le_sum (s := univ) (f := fun k => w k * q (some k) ω) (fun k _ => mul_nonneg (hw.1 _) ((hq _).1 _)) (mem_univ j)).trans_eq ((hmean ω).trans hz)
      · simp [γ,hz]; field_simp
    have ir := add_le_add (mul_le_mul_of_nonneg_left (implIR p0 hp0 f hf u a0 φ0 v0 hi0) ha)
      (mul_le_mul_of_nonneg_left (implIR p1 hp1 f hf u a0 φ1 v1 hi1) hb)
    have hIR : (∑ ω, ∑ t, ∑ a, v none a t ω * u a t ω) ≤
        ∑ b, w b * ∑ ω, ∑ t, ∑ a, v (some b) a t ω * u a t ω := by
      change (∑ ω, ∑ t, ∑ a, outVec p f a0 a t ω * u a t ω) ≤ _
      rw [pairOut]; simpa [p,q,w,v,add_mul,sum_add_distrib,mul_sum,mul_assoc] using ir
    simpa [v,w] using branchGlue p hp f hf u a0 enc d hd w hw q rfl hq γ hγ hm v φ hi hIR
