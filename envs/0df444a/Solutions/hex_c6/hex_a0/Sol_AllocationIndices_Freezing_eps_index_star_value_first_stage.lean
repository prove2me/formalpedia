-- Prove2me | solution 1 for AllocationIndices.Freezing.eps_index_star_value_first_stage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:40:55.511926+00:00
-- url     : https://prove2.me/submissions/b9d8e0f0-cf1a-4778-8f38-95fe9c053f79

import Definitions.hex_86.hex_02.Def_AllocationIndices_Freezing_Model
import Theorems.hex_64.hex_0f.Thm_MarkovChainCLT_traj_map_shift_eq_comap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory ENNReal Finset Preorder

namespace FSReg

open BanditAlgorithm

variable {S : Type*} [MeasurableSpace S]

lemma chain_eq (P : Kernel S S) [IsMarkovKernel P] (x : S) :
    markovChainMeasure P x = Kernel.traj (markovChainStep P) 0 (fun _ => x) := by
  have h0 : (MeasurableEquiv.piUnique (fun _ : Iic 0 => S)).symm x = fun _ => x := by
    funext i
    have hi : i = default := Subsingleton.elim _ _
    subst hi; rfl
  rw [markovChainMeasure, Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.measurable _), h0,
    Measure.dirac_bind (Kernel.measurable _)]

instance chain_prob (P : Kernel S S) [IsMarkovKernel P] (x : S) :
    IsProbabilityMeasure (markovChainMeasure P x) := by
  rw [chain_eq]; infer_instance

lemma step_apply (P : Kernel S S) (m : ℕ) (z : Π _i : Iic m, S) :
    markovChainStep P m z = P (z ⟨m, mem_Iic.2 le_rfl⟩) := by
  rw [markovChainStep, Kernel.comap_apply]

lemma markov_step0 (P : Kernel S S) [IsMarkovKernel P] (x : S) (m : ℕ)
    (φ : (Π _i : Iic m, S) × S → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω, φ (frestrictLe m ω, ω (m+1)) ∂(markovChainMeasure P x) =
      ∫⁻ ω, ∫⁻ y, φ (frestrictLe m ω, y) ∂(P (ω m)) ∂(markovChainMeasure P x) := by
  rw [chain_eq]
  have h1 := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ => S) (κ := markovChainStep P)
    (Nat.zero_le m) (x₀ := fun _ => x)
  have h2 := Kernel.traj_map_frestrictLe (X := fun _ => S) (κ := markovChainStep P) 0 m
  rw [← lintegral_map hφ (by fun_prop), ← h1, Measure.lintegral_compProd hφ]
  simp_rw [step_apply]
  have hF : Measurable (fun z : Π _i : Iic m, S => ∫⁻ y, φ (z, y) ∂(P (z ⟨m, mem_Iic.2 le_rfl⟩))) := by
    have := Measurable.lintegral_kernel_prod_right' (κ := markovChainStep P m) hφ
    simpa only [step_apply] using this
  rw [← h2, Kernel.map_apply _ (measurable_frestrictLe m), lintegral_map hF (measurable_frestrictLe m)]
  rfl

/-- one-step Markov property, general dependence form. -/
lemma markov_step (P : Kernel S S) [IsMarkovKernel P] (x : S) (m : ℕ)
    (Φ : (ℕ → S) → S → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ))
    (hdep : ∀ ω ω' y, (∀ v ≤ m, ω v = ω' v) → Φ ω y = Φ ω' y) :
    ∫⁻ ω, Φ ω (ω (m+1)) ∂(markovChainMeasure P x) =
      ∫⁻ ω, ∫⁻ y, Φ ω y ∂(P (ω m)) ∂(markovChainMeasure P x) := by
  let ext : (Π _i : Iic m, S) → ℕ → S := fun z v => z ⟨min v m, mem_Iic.2 (min_le_right _ _)⟩
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ (fun v => measurable_pi_apply _)
  have hre : ∀ ω : ℕ → S, ∀ v ≤ m, ext (frestrictLe m ω) v = ω v := by
    intro ω v hv
    simp [ext, frestrictLe_apply, min_eq_left hv]
  have key := markov_step0 P x m (fun p => Φ (ext p.1) p.2)
    (hΦ.comp ((hext.comp measurable_fst).prodMk measurable_snd))
  have e1 : ∀ ω y, Φ (ext (frestrictLe m ω)) y = Φ ω y := fun ω y => hdep _ _ y (hre ω)
  simp only [e1] at key
  exact key

lemma ae_zero [MeasurableSingletonClass S] (P : Kernel S S) [IsMarkovKernel P] (x : S) :
    ∀ᵐ ω ∂(markovChainMeasure P x), ω 0 = x := by
  rw [chain_eq]
  have h2 := Kernel.traj_map_frestrictLe (X := fun _ => S) (κ := markovChainStep P) 0 0
  have hm : (Kernel.traj (markovChainStep P) 0 (fun _ => x)).map (frestrictLe (π := fun _ => S) 0) =
      Measure.dirac (fun _ : Iic 0 => x) := by
    rw [← Kernel.map_apply _ (measurable_frestrictLe 0), h2, Kernel.partialTraj_self, Kernel.id_apply]
  have : ∀ᵐ z ∂(Measure.dirac (fun _ : Iic 0 => x)), z ⟨0, mem_Iic.2 le_rfl⟩ = x := by
    rw [ae_dirac_eq]; exact Filter.eventually_pure.2 rfl
  rw [← hm] at this
  exact ae_of_ae_map (measurable_frestrictLe 0).aemeasurable this

/-- one-step transition operator on nonnegative functions -/
noncomputable def Pe (P : Kernel S S) (h : S → ℝ≥0∞) (y : S) : ℝ≥0∞ := ∫⁻ z, h z ∂P y

lemma Pe_meas (P : Kernel S S) [IsMarkovKernel P] {h : S → ℝ≥0∞} (hh : Measurable h) :
    Measurable (Pe P h) := hh.lintegral_kernel

lemma Pe_iter_meas (P : Kernel S S) [IsMarkovKernel P] {h : S → ℝ≥0∞} (hh : Measurable h) (t : ℕ) :
    Measurable ((Pe P)^[t] h) := by
  induction t generalizing h with
  | zero => exact hh
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (Pe_meas P hh)

lemma shift_iter (P : Kernel S S) [IsMarkovKernel P] (x : S) {h : S → ℝ≥0∞} (hh : Measurable h)
    (m t : ℕ) :
    ∫⁻ ω, h (ω (m + t)) ∂(markovChainMeasure P x) =
      ∫⁻ ω, ((Pe P)^[t] h) (ω m) ∂(markovChainMeasure P x) := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    have e1 := markov_step P x (m + t) (fun _ y => h y) (hh.comp measurable_snd)
      (fun _ _ _ _ => rfl)
    rw [show m + (t + 1) = m + t + 1 by omega, e1, Function.iterate_succ_apply]
    exact ih (Pe_meas P hh)

lemma eval_iter [MeasurableSingletonClass S] (P : Kernel S S) [IsMarkovKernel P] (x : S)
    {h : S → ℝ≥0∞} (hh : Measurable h) (t : ℕ) :
    ∫⁻ ω, h (ω t) ∂(markovChainMeasure P x) = ((Pe P)^[t] h) x := by
  have := shift_iter P x hh 0 t
  rw [zero_add] at this
  rw [this, lintegral_congr_ae ((ae_zero P x).mono fun ω hω => by rw [hω]), lintegral_const,
    measure_univ, mul_one]

/-- Markov step for arm `b` of a product of chains. -/
lemma stack_step {k : ℕ} (P : Kernel S S) [IsMarkovKernel P] (x : Fin k → S) (b : Fin k) (m : ℕ)
    (Φ : (Fin k → ℕ → S) → S → ℝ≥0∞) (hΦ : Measurable (Function.uncurry Φ))
    (hdep : ∀ ω ω' y, (∀ v ≤ m, ω b v = ω' b v) → (∀ i, i ≠ b → ω i = ω' i) → Φ ω y = Φ ω' y) :
    ∫⁻ ω, Φ ω (ω b (m+1)) ∂(Measure.pi (fun i => markovChainMeasure P (x i))) =
      ∫⁻ ω, ∫⁻ y, Φ ω y ∂(P (ω b m)) ∂(Measure.pi (fun i => markovChainMeasure P (x i))) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := b.isLt; omega⟩
  set μ : Fin (n+1) → Measure (ℕ → S) := fun i => markovChainMeasure P (x i) with hμ
  have hmp := measurePreserving_piFinSuccAbove μ b
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℕ → S) b with he
  have hmap : Measure.pi μ = ((μ b).prod (Measure.pi fun j => μ (b.succAbove j))).map e.symm := by
    rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  have F1m : Measurable (fun ω : Fin (n+1) → ℕ → S => Φ ω (ω b (m+1))) :=
    hΦ.comp (measurable_id.prodMk ((measurable_pi_apply _).comp (measurable_pi_apply b)))
  have F2m : Measurable (fun ω : Fin (n+1) → ℕ → S => ∫⁻ y, Φ ω y ∂(P (ω b m))) := by
    have := Measurable.lintegral_kernel_prod_right' (κ := P.comap (fun ω : Fin (n+1) → ℕ → S => ω b m)
      ((measurable_pi_apply _).comp (measurable_pi_apply b))) hΦ
    simpa only [Kernel.comap_apply, Function.uncurry_apply_pair] using this
  rw [hmap, lintegral_map F1m e.symm.measurable, lintegral_map F2m e.symm.measurable,
    lintegral_prod_symm (fun a => Φ (e.symm a) (e.symm a b (m + 1)))
      (F1m.comp e.symm.measurable).aemeasurable,
    lintegral_prod_symm (fun a => ∫⁻ y, Φ (e.symm a) y ∂P (e.symm a b m))
      (F2m.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun z => ?_
  have hsymm : ∀ w : ℕ → S, e.symm (w, z) = Fin.insertNth (α := fun _ => ℕ → S) b w z := fun w => rfl
  simp only [hsymm, Fin.insertNth_apply_same]
  refine markov_step P (x b) m (fun w y => Φ (Fin.insertNth (α := fun _ => ℕ → S) b w z) y) ?_ ?_
  · have hins : Measurable (fun w : ℕ → S => Fin.insertNth (α := fun _ => ℕ → S) b w z) :=
      e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    exact hΦ.comp ((hins.comp measurable_fst).prodMk measurable_snd)
  · intro w w' y hw
    apply hdep
    · simpa using hw
    · intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp

set_option linter.unusedSectionVars false

section Coupling
variable {k : ℕ}

def cnt {n : ℕ} (a : Fin n → Fin k) (i : Fin k) (t : ℕ) : ℕ :=
  ∑ s : Fin n, if (s : ℕ) < t ∧ a s = i then 1 else 0

def hist {n : ℕ} (a : Fin n → Fin k) (ω : Fin k → ℕ → S) (t : Fin n) :
    MarkovBanditHistory k S t :=
  ((fun u : Fin (t : ℕ) ↦ ((fun i ↦ ω i (cnt a i u)), a ⟨u, lt_trans u.isLt t.isLt⟩)),
    fun i ↦ ω i (cnt a i t))

def histN {n : ℕ} (a : Fin n → Fin k) (ω : Fin k → ℕ → S) : MarkovBanditHistory k S n :=
  ((fun u : Fin n ↦ ((fun i ↦ ω i (cnt a i u)), a u)), fun i ↦ ω i (cnt a i n))

noncomputable def lik {n : ℕ} (π : MarkovBanditPolicy k S) (a : Fin n → Fin k)
    (ω : Fin k → ℕ → S) : ℝ≥0∞ :=
  ∏ t : Fin n, (π.select t) (hist a ω t) {a t}

noncomputable def stack (P : Kernel S S) [IsMarkovKernel P] (x : Fin k → S) :
    Measure (Fin k → ℕ → S) :=
  Measure.pi (fun i => markovChainMeasure P (x i))

instance stack_prob (P : Kernel S S) [IsMarkovKernel P] (x : Fin k → S) :
    IsProbabilityMeasure (stack P x) := by
  unfold stack; infer_instance

lemma cnt_mono {n : ℕ} (a : Fin n → Fin k) (i : Fin k) {t t' : ℕ} (h : t ≤ t') :
    cnt a i t ≤ cnt a i t' := by
  unfold cnt
  apply Finset.sum_le_sum
  intro s _
  by_cases h1 : (s : ℕ) < t ∧ a s = i
  · rw [if_pos h1, if_pos ⟨lt_of_lt_of_le h1.1 h, h1.2⟩]
  · rw [if_neg h1]; exact Nat.zero_le _

lemma snoc_lt {n : ℕ} (a : Fin n → Fin k) (b : Fin k) (j : Fin (n+1)) (h : (j : ℕ) < n) :
    Fin.snoc (α := fun _ => Fin k) a b j = a ⟨j, h⟩ := by
  rw [Fin.snoc, dif_pos h]; rfl

lemma cnt_snoc_le {n : ℕ} (a : Fin n → Fin k) (b : Fin k) (i : Fin k) {t : ℕ} (ht : t ≤ n) :
    cnt (Fin.snoc (α := fun _ => Fin k) a b) i t = cnt a i t := by
  unfold cnt
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (fun h => absurd h.1 (by omega)), add_zero]

lemma cnt_snoc_last {n : ℕ} (a : Fin n → Fin k) (b : Fin k) (i : Fin k) :
    cnt (Fin.snoc (α := fun _ => Fin k) a b) i (n+1) = cnt a i n + if b = i then 1 else 0 := by
  unfold cnt
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_last]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : (s : ℕ) < n := s.isLt
    have h2 : (s : ℕ) < n + 1 := by omega
    simp [h1, h2]
  · simp

lemma cnt_zero {n : ℕ} (a : Fin n → Fin k) (i : Fin k) : cnt a i 0 = 0 := by
  simp [cnt]

lemma hist_snoc_cast {n : ℕ} (a : Fin n → Fin k) (b : Fin k) (ω : Fin k → ℕ → S) (t : Fin n) :
    hist (Fin.snoc (α := fun _ => Fin k) a b) ω (Fin.castSucc t) = hist a ω t := by
  have ht : (t : ℕ) ≤ n := t.isLt.le
  unfold hist
  refine Prod.ext ?_ ?_
  · funext u
    have hu : (u : ℕ) < n := lt_trans u.isLt t.isLt
    refine Prod.ext ?_ ?_
    · funext i
      exact congrArg (ω i) (cnt_snoc_le a b i hu.le)
    · exact snoc_lt a b _ hu
  · funext i
    exact congrArg (ω i) (cnt_snoc_le a b i ht)

lemma hist_snoc_last {n : ℕ} (a : Fin n → Fin k) (b : Fin k) (ω : Fin k → ℕ → S) :
    hist (Fin.snoc (α := fun _ => Fin k) a b) ω (Fin.last n) = histN a ω := by
  unfold hist histN
  refine Prod.ext ?_ ?_
  · funext u
    have hu : (u : ℕ) < n := u.isLt
    refine Prod.ext ?_ ?_
    · funext i
      exact congrArg (ω i) (cnt_snoc_le a b i hu.le)
    · exact snoc_lt a b _ hu
  · funext i
    exact congrArg (ω i) (cnt_snoc_le a b i le_rfl)

lemma histN_snoc {n : ℕ} (a : Fin n → Fin k) (b : Fin k) (ω : Fin k → ℕ → S) :
    histN (Fin.snoc (α := fun _ => Fin k) a b) ω =
      (Fin.snoc (α := fun _ ↦ (Fin k → S) × Fin k) (histN a ω).1 ((histN a ω).2, b),
        Function.update (histN a ω).2 b (ω b (cnt a b n + 1))) := by
  refine Prod.ext ?_ ?_
  · funext u
    induction u using Fin.lastCases with
    | last =>
      simp only [histN, Fin.snoc_last, Fin.val_last]
      refine Prod.ext ?_ rfl
      funext i
      exact congrArg (ω i) (cnt_snoc_le a b i le_rfl)
    | cast u' =>
      simp only [histN, Fin.snoc_castSucc, Fin.val_castSucc]
      refine Prod.ext ?_ rfl
      funext i
      exact congrArg (ω i) (cnt_snoc_le a b i u'.isLt.le)
  · funext i
    simp only [histN, cnt_snoc_last]
    by_cases hi : i = b
    · subst hi; simp
    · rw [Function.update_of_ne hi, if_neg (Ne.symm hi), add_zero]

lemma lik_snoc {n : ℕ} (π : MarkovBanditPolicy k S) (a : Fin n → Fin k) (b : Fin k)
    (ω : Fin k → ℕ → S) :
    lik π (Fin.snoc (α := fun _ => Fin k) a b) ω = lik π a ω * π.select n (histN a ω) {b} := by
  unfold lik
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [hist_snoc_cast, Fin.snoc_castSucc]
    rfl
  · rw [hist_snoc_last, Fin.snoc_last]
    rfl

lemma histN_meas {n : ℕ} (a : Fin n → Fin k) :
    Measurable (fun ω : Fin k → ℕ → S => histN a ω) := by
  unfold histN
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda _ fun u => Measurable.prodMk ?_ measurable_const
    exact measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)
  · exact measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)

lemma hist_meas {n : ℕ} (a : Fin n → Fin k) (t : Fin n) :
    Measurable (fun ω : Fin k → ℕ → S => hist a ω t) := by
  unfold hist
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda _ fun u => Measurable.prodMk ?_ measurable_const
    exact measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)
  · exact measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)

lemma lik_meas {n : ℕ} (π : MarkovBanditPolicy k S) (a : Fin n → Fin k) :
    Measurable (fun ω : Fin k → ℕ → S => lik π a ω) := by
  unfold lik
  exact Finset.measurable_prod _ fun t _ =>
    (Kernel.measurable_coe _ (measurableSet_singleton _)).comp (hist_meas a t)

lemma hist_dep {n : ℕ} (a : Fin n → Fin k) (ω ω' : Fin k → ℕ → S)
    (h : ∀ i v, v ≤ cnt a i n → ω i v = ω' i v) :
    histN a ω = histN a ω' ∧ ∀ t, hist a ω t = hist a ω' t := by
  have hc : ∀ i (u : ℕ), u ≤ n → ω i (cnt a i u) = ω' i (cnt a i u) :=
    fun i u hu => h i _ (cnt_mono a i hu)
  refine ⟨?_, fun t => ?_⟩
  · unfold histN
    congr 1
    · funext u; congr 1; funext i; exact hc i u u.isLt.le
    · funext i; exact hc i n le_rfl
  · unfold hist
    congr 1
    · funext u; congr 1; funext i; exact hc i u (by have := u.isLt; have := t.isLt; omega)
    · funext i; exact hc i t t.isLt.le

lemma lik_dep {n : ℕ} (π : MarkovBanditPolicy k S) (a : Fin n → Fin k) (ω ω' : Fin k → ℕ → S)
    (h : ∀ i v, v ≤ cnt a i n → ω i v = ω' i v) : lik π a ω = lik π a ω' := by
  unfold lik
  exact Finset.prod_congr rfl fun t _ => by rw [(hist_dep a ω ω' h).2 t]

lemma stack_ae_zero [MeasurableSingletonClass S] (P : Kernel S S) [IsMarkovKernel P]
    (x : Fin k → S) : ∀ᵐ ω ∂(stack P x), ∀ i, ω i 0 = x i := by
  rw [ae_all_iff]; intro i
  unfold stack
  exact (Measure.tendsto_eval_ae_ae (μ := fun i => markovChainMeasure P (x i)) (i := i)).eventually
    (ae_zero P (x i))

theorem coupling [MeasurableSingletonClass S] (P : Kernel S S) [IsMarkovKernel P]
    (π : MarkovBanditPolicy k S) (x : Fin k → S) (n : ℕ)
    (G : MarkovBanditHistory k S n → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ h, G h ∂(markovBanditMeasure P π x n) =
      ∑ a : Fin n → Fin k, ∫⁻ ω, lik π a ω * G (histN a ω) ∂(stack P x) := by
  induction n with
  | zero =>
    rw [markovBanditMeasure, lintegral_dirac' _ hG, Fintype.sum_unique]
    rw [lintegral_congr_ae ((stack_ae_zero P x).mono fun ω hω => ?_), lintegral_const,
      measure_univ, mul_one]
    have e1 : lik π (default : Fin 0 → Fin k) ω = 1 := by simp [lik]
    have e2 : histN (default : Fin 0 → Fin k) ω = ((fun t => t.elim0), x) := by
      refine Prod.ext ?_ ?_
      · funext u; exact u.elim0
      · funext i; simp [histN, cnt_zero, hω i]
    show lik π (default : Fin 0 → Fin k) ω * G (histN default ω) = G ((fun t => t.elim0), x)
    rw [e1, e2, one_mul]
  | succ n ih =>
    have hsn := measurable_markovBanditSnoc (S := S) (k := k) (n := n)
    rw [markovBanditMeasure, lintegral_map hG hsn]
    refine Eq.trans (Measure.lintegral_compProd (hG.comp hsn)) ?_
    let H : MarkovBanditHistory k S n → Fin k → S → ℝ≥0∞ := fun h b y =>
      G (Fin.snoc (α := fun _ ↦ (Fin k → S) × Fin k) h.1 (h.2, b), Function.update h.2 b y)
    have hHm : ∀ b, Measurable (fun p : MarkovBanditHistory k S n × S => H p.1 b p.2) := fun b =>
      hG.comp (hsn.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    let G' : MarkovBanditHistory k S n → ℝ≥0∞ := fun h =>
      ∑ b : Fin k, π.select n h {b} * ∫⁻ y, H h b y ∂(P (h.2 b))
    have hIm : ∀ b, Measurable (fun h : MarkovBanditHistory k S n => ∫⁻ y, H h b y ∂(P (h.2 b))) := by
      intro b
      have := Measurable.lintegral_kernel_prod_right' (κ := P.comap
        (fun h : MarkovBanditHistory k S n => h.2 b) ((measurable_pi_apply b).comp measurable_snd)) (hHm b)
      simpa only [Kernel.comap_apply] using this
    have hG'm : Measurable G' := Finset.measurable_sum _ fun b _ =>
      (Kernel.measurable_coe _ (measurableSet_singleton b)).mul (hIm b)
    have hinner : ∀ h : MarkovBanditHistory k S n,
        ∫⁻ q, G (Fin.snoc (α := fun _ ↦ (Fin k → S) × Fin k) h.1 (h.2, q.1),
          Function.update h.2 q.1 q.2) ∂(markovBanditStepKernel P π n h) = G' h := by
      intro h
      rw [markovBanditStepKernel, Kernel.lintegral_compProd _ _ _ ?_, lintegral_fintype]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Kernel.comap_apply, mul_comm]
      · exact hG.comp (hsn.comp (measurable_const.prodMk measurable_id))
    refine Eq.trans (lintegral_congr fun h => hinner h) ?_
    rw [ih G' hG'm]
    rw [← (Fin.snocEquiv (fun _ => Fin k)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [G', Finset.mul_sum]
    rw [lintegral_finsetSum _ fun b _ => ?_]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, lik_snoc, histN_snoc]
      -- apply the stack Markov step for arm b at level cnt a b n
      have hΦ : Measurable (Function.uncurry fun (ω : Fin k → ℕ → S) (y : S) =>
          lik π a ω * π.select n (histN a ω) {b} * H (histN a ω) b y) := by
        refine ((lik_meas π a).comp measurable_fst |>.mul
          ((Kernel.measurable_coe _ (measurableSet_singleton b)).comp
            ((histN_meas a).comp measurable_fst))).mul ?_
        exact (hHm b).comp (((histN_meas a).comp measurable_fst).prodMk measurable_snd)
      have key := stack_step P x b (cnt a b n)
        (fun ω y => lik π a ω * π.select n (histN a ω) {b} * H (histN a ω) b y) hΦ
        (fun ω ω' y hb ho => by
          have hall : ∀ i v, v ≤ cnt a i n → ω i v = ω' i v := by
            intro i v hv
            by_cases hi : i = b
            · subst hi; exact hb v hv
            · rw [ho i hi]
          simp only [lik_dep π a ω ω' hall, (hist_dep a ω ω' hall).1])
      unfold stack
      refine Eq.trans ?_ key.symm
      refine lintegral_congr fun ω => ?_
      rw [lintegral_const_mul _ ?_, mul_assoc]
      · rfl
      · exact (hHm b).comp (measurable_const.prodMk measurable_id)
    · exact (lik_meas π a).mul (((Kernel.measurable_coe _ (measurableSet_singleton b)).comp
        (histN_meas a)).mul ((hIm b).comp (histN_meas a)))

end Coupling


/-! ## Definitions for the first-stage regeneration -/

section Defs
variable {k : ℕ}

/-- A deterministic selector: the bandit continued after each history. -/
abbrev Selector (k : ℕ) (S : Type*) := (n : ℕ) → MarkovBanditHistory k S n → Fin k

/-- The actions taken in the first `n` rounds when the deterministic selector `σ` is run on the
stack `ω` of arm trajectories. -/
def actF (σ : Selector k S) (ω : Fin k → ℕ → S) : (n : ℕ) → Fin n → Fin k
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (α := fun _ => Fin k) (actF σ ω n) (σ n (histN (actF σ ω n) ω))

/-- The arm continued at round `t`. -/
def armAt (σ : Selector k S) (ω : Fin k → ℕ → S) (t : ℕ) : Fin k :=
  σ t (histN (actF σ ω t) ω)

/-- The reward collected at round `t`. -/
noncomputable def roundR (σ : Selector k S) (r : S → ℝ) (ω : Fin k → ℕ → S) (t : ℕ) : ℝ :=
  r (ω (armAt σ ω t) (cnt (actF σ ω t) (armAt σ ω t) t))

/-- The pathwise total discounted reward. -/
noncomputable def pathV (σ : Selector k S) (r : S → ℝ) (a : ℝ) (ω : Fin k → ℕ → S) : ℝ :=
  ∑' t : ℕ, a ^ t * roundR σ r ω t

/-- Shift the trajectory of arm `i` by `s` steps, keeping the other arms. -/
def shiftStack (s : ℕ) (i : Fin k) (ω : Fin k → ℕ → S) : Fin k → ℕ → S :=
  Function.update ω i (fun u => ω i (s + u))

/-- Concatenate `s` past state-vectors with a path of `m + 1` state-vectors. -/
def catPath {s m : ℕ} (pre : Fin s → Fin k → S) (y : Fin (m + 1) → Fin k → S) :
    Fin (s + m + 1) → Fin k → S :=
  fun j => if h : (j : ℕ) < s then pre ⟨j, h⟩ else y ⟨(j : ℕ) - s, by omega⟩

/-- The stage rule followed after `s` decision times whose state-vectors were `pre`. -/
def shiftRule (ρ : AllocationIndices.Freezing.StageRule k S) (s : ℕ) (pre : Fin s → Fin k → S) :
    AllocationIndices.Freezing.StageRule k S where
  arm m y := ρ.arm (s + m) (catPath pre y)
  stop m y := ρ.stop (s + m) (catPath pre y)

/-- The continuation rule after a first stage of length `n` in which only arm `i` moved, along the
trajectory `w`, from the initial state-vector `x`. -/
def contRule (ρ : AllocationIndices.Freezing.StageRule k S) (x : Fin k → S) (i : Fin k) (n : ℕ)
    (w : ℕ → S) : AllocationIndices.Freezing.StageRule k S :=
  shiftRule ρ n (fun v => Function.update x i (w v))

/-- The selector of a stage rule. -/
def ruleSel (ρ : AllocationIndices.Freezing.StageRule k S) : Selector k S :=
  fun _ h => ρ.prescribedArm h

/-- The deterministic policy of a selector. -/
noncomputable def detPolicy [Countable S] [MeasurableSingletonClass S] (σ : Selector k S) :
    MarkovBanditPolicy k S where
  select n := Kernel.deterministic (σ n) (measurable_of_countable _)
  markov _ := inferInstance

end Defs

end FSReg


set_option autoImplicit false

open MeasureTheory ProbabilityTheory ENNReal Finset BanditAlgorithm

namespace FSReg

variable {S : Type*} [MeasurableSpace S] {k : ℕ}

section AHelpers

lemma A_actF_zero (σ : Selector k S) (ω : Fin k → ℕ → S) :
    actF σ ω 0 = Fin.elim0 := rfl

lemma A_actF_succ (σ : Selector k S) (ω : Fin k → ℕ → S) (n : ℕ) :
    actF σ ω (n + 1) = Fin.snoc (α := fun _ => Fin k) (actF σ ω n) (armAt σ ω n) := rfl

variable [Countable S] [MeasurableSingletonClass S]

lemma A_meas_histN_comp {n : ℕ} {f : (Fin k → ℕ → S) → (Fin n → Fin k)} (hf : Measurable f) :
    Measurable (fun ω => histN (f ω) ω) := by
  have h2 : Measurable (fun p : (Fin n → Fin k) × (Fin k → ℕ → S) => histN p.1 p.2) :=
    measurable_from_prod_countable_right fun a => histN_meas a
  exact h2.comp (hf.prodMk measurable_id)

lemma A_meas_actF (σ : Selector k S) (n : ℕ) : Measurable (fun ω => actF σ ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hb : Measurable (fun ω => armAt σ ω n) :=
      (measurable_of_countable (σ n)).comp (A_meas_histN_comp ih)
    have hs : Measurable (fun p : (Fin n → Fin k) × Fin k =>
        Fin.snoc (α := fun _ => Fin k) p.1 p.2) := measurable_of_countable _
    exact hs.comp (ih.prodMk hb)

lemma A_meas_HN (σ : Selector k S) (n : ℕ) :
    Measurable (fun ω => histN (actF σ ω n) ω) := A_meas_histN_comp (A_meas_actF σ n)

lemma A_meas_roundR (σ : Selector k S) (r : S → ℝ) (t : ℕ) :
    Measurable (fun ω => roundR σ r ω t) := by
  have hΨ : Measurable (fun p : (Fin t → Fin k) × (Fin k → ℕ → S) =>
      r (p.2 (σ t (histN p.1 p.2)) (cnt p.1 (σ t (histN p.1 p.2)) t))) := by
    refine measurable_from_prod_countable_right fun a => ?_
    have hΦ : Measurable (fun q : MarkovBanditHistory k S t × (Fin k → ℕ → S) =>
        r (q.2 (σ t q.1) (cnt a (σ t q.1) t))) := by
      refine measurable_from_prod_countable_right fun h => ?_
      show Measurable fun y : Fin k → ℕ → S => r (y (σ t h) (cnt a (σ t h) t))
      exact (measurable_of_countable r).comp
        ((measurable_pi_apply (cnt a (σ t h) t)).comp (measurable_pi_apply (σ t h)))
    exact hΦ.comp ((histN_meas a).prodMk measurable_id)
  exact hΨ.comp ((A_meas_actF σ t).prodMk measurable_id)

lemma A_sel_singleton (π : MarkovBanditPolicy k S) (σ : Selector k S)
    (hπ : ∀ n h, (π.select n) h {σ n h} = 1) (n : ℕ) (h : MarkovBanditHistory k S n)
    (c : Fin k) : (π.select n) h {c} = if c = σ n h then 1 else 0 := by
  split_ifs with hc
  · rw [hc]; exact hπ n h
  · have h0 : (π.select n) h {σ n h}ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_singleton _)).2 (hπ n h)
    exact measure_mono_null (fun y hy => by
      simp only [Set.mem_singleton_iff] at hy
      subst hy; simpa using hc) h0

lemma A_lik_eq (π : MarkovBanditPolicy k S) (σ : Selector k S)
    (hπ : ∀ n h, (π.select n) h {σ n h} = 1) (ω : Fin k → ℕ → S) :
    ∀ (n : ℕ) (a : Fin n → Fin k), lik π a ω = if a = actF σ ω n then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro a
    have : a = actF σ ω 0 := Subsingleton.elim _ _
    rw [if_pos this]
    simp [lik]
  | succ n ih =>
    intro a
    rw [← Fin.snoc_init_self a, lik_snoc, ih, A_actF_succ]
    by_cases h1 : Fin.init a = actF σ ω n
    · rw [if_pos h1, one_mul, A_sel_singleton π σ hπ, h1]
      have hiff : (Fin.snoc (α := fun _ => Fin k) (actF σ ω n) (a (Fin.last n)) =
          Fin.snoc (α := fun _ => Fin k) (actF σ ω n) (armAt σ ω n)) ↔
          a (Fin.last n) = armAt σ ω n := by
        constructor
        · intro he
          simpa using congrArg (fun f : Fin (n+1) → Fin k => f (Fin.last n)) he
        · intro he; rw [he]
      simp only [hiff]
      rfl
    · rw [if_neg h1, zero_mul, if_neg]
      intro he
      apply h1
      have := congrArg (fun f : Fin (n+1) → Fin k => Fin.init f) he
      simpa using this

lemma A_lintegral_eq (P : Kernel S S) [IsMarkovKernel P] (π : MarkovBanditPolicy k S)
    (σ : Selector k S) (hπ : ∀ n h, (π.select n) h {σ n h} = 1) (x : Fin k → S) (n : ℕ)
    (G : MarkovBanditHistory k S n → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ h, G h ∂(markovBanditMeasure P π x n) =
      ∫⁻ ω, G (histN (actF σ ω n) ω) ∂(stack P x) := by
  rw [coupling P π x n G hG]
  have hite : ∀ (a : Fin n → Fin k) ω, lik π a ω * G (histN a ω) =
      if a = actF σ ω n then G (histN (actF σ ω n) ω) else 0 := by
    intro a ω
    rw [A_lik_eq π σ hπ ω n a]
    split_ifs with h
    · rw [one_mul, h]
    · rw [zero_mul]
  simp_rw [hite]
  rw [← lintegral_finsetSum]
  · refine lintegral_congr fun ω => ?_
    rw [Finset.sum_ite_eq' Finset.univ (actF σ ω n) (fun _ => G (histN (actF σ ω n) ω))]
    simp
  · intro a _
    refine Measurable.ite ?_ (hG.comp (A_meas_HN σ n)) measurable_const
    exact (A_meas_actF σ n) (measurableSet_singleton a) |>.congr (by ext ω; simp [eq_comm])

lemma A_map_eq (P : Kernel S S) [IsMarkovKernel P] (π : MarkovBanditPolicy k S)
    (σ : Selector k S) (hπ : ∀ n h, (π.select n) h {σ n h} = 1) (x : Fin k → S) (n : ℕ) :
    markovBanditMeasure P π x n = (stack P x).map (fun ω => histN (actF σ ω n) ω) := by
  ext A hA
  rw [Measure.map_apply (A_meas_HN σ n) hA, ← lintegral_indicator_one hA,
    A_lintegral_eq P π σ hπ x n _ ((measurable_one).indicator hA),
    ← lintegral_indicator_one ((A_meas_HN σ n) hA)]
  rfl

lemma A_round_eq (P : Kernel S S) [IsMarkovKernel P] (r : S → ℝ) (π : MarkovBanditPolicy k S)
    (σ : Selector k S) (hπ : ∀ n h, (π.select n) h {σ n h} = 1) (x : Fin k → S) (t : ℕ) :
    markovBanditRoundReward P r π x t = ∫ ω, roundR σ r ω t ∂stack P x := by
  unfold markovBanditRoundReward
  rw [A_map_eq P π σ hπ x (t + 1), integral_map (A_meas_HN σ (t + 1)).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [A_actF_succ, histN_snoc, Fin.snoc_last, roundR]
  rfl

end AHelpers

/-- The pathwise value is measurable. -/
theorem measurable_pathV [Countable S] [MeasurableSingletonClass S] (σ : Selector k S)
    (r : S → ℝ) (a : ℝ) : Measurable (pathV σ r a) := by
  unfold pathV
  exact Measurable.tsum fun t => measurable_const.mul (A_meas_roundR σ r t)

/-- The pathwise value is bounded by `M / (1 - a)`. -/
theorem abs_pathV_le {r : S → ℝ} {M : ℝ} (hM : ∀ y, |r y| ≤ M) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) (σ : Selector k S) (ω : Fin k → ℕ → S) :
    |pathV σ r a ω| ≤ M / (1 - a) := by
  have hgeo : HasSum (fun t : ℕ ↦ M * a ^ t) (M * (1 - a)⁻¹) :=
    (hasSum_geometric_of_lt_one ha0 ha1).mul_left M
  have := tsum_of_norm_bounded hgeo (f := fun t ↦ a ^ t * roundR σ r ω t)
    (fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg ha0 t))
  unfold pathV
  rw [div_eq_mul_inv]
  simpa [Real.norm_eq_abs] using this

/-- Stack coupling for a deterministic policy: the value of a policy that follows the selector
`σ` with probability one is the expected pathwise value over independent arm trajectories. -/
theorem det_value_eq [Countable S] [MeasurableSingletonClass S] (P : Kernel S S)
    [IsMarkovKernel P] {r : S → ℝ} {M : ℝ} (hM : ∀ y, |r y| ≤ M) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) (π : MarkovBanditPolicy k S) (σ : Selector k S)
    (hπ : ∀ n h, (π.select n) h {σ n h} = 1) (x : Fin k → S) :
    markovBanditDiscountedValue P r a π x = ∫ ω, pathV σ r a ω ∂stack P x := by
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hMM : ∀ y, |r y| ≤ M' := fun y => (hM y).trans (le_max_left _ _)
  unfold markovBanditDiscountedValue pathV
  simp_rw [A_round_eq P r π σ hπ x, ← integral_const_mul]
  have hmeas : ∀ t, Measurable (fun ω => a ^ t * roundR σ r ω t) :=
    fun t => measurable_const.mul (A_meas_roundR σ r t)
  have hbd : ∀ t ω, ‖a ^ t * roundR σ r ω t‖ₑ ≤ ENNReal.ofReal (M' * a ^ t) := by
    intro t ω
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg ha0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMM _) (pow_nonneg ha0 t)
  rw [integral_tsum (fun t => (hmeas t).aestronglyMeasurable)]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun t =>
    (lintegral_mono fun ω => hbd t ω).trans (le_of_eq (by
      rw [lintegral_const, measure_univ, mul_one])))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg hM'0 (pow_nonneg ha0 t))
    ((summable_geometric_of_lt_one ha0 ha1).mul_left M')]
  exact ENNReal.ofReal_ne_top

end FSReg


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open MeasureTheory ProbabilityTheory ENNReal Finset BanditAlgorithm AllocationIndices
open AllocationIndices.Freezing

namespace FSReg

variable {S : Type*} [MeasurableSpace S] {k : ℕ}

lemma B_stop_local_le {τ : (ℕ → S) → ℕ∞} (hτ : IsTrajStoppingTime τ) (n : ℕ) {w w' : ℕ → S}
    (h : ∀ v ≤ n, w v = w' v) : τ w ≤ n ↔ τ w' ≤ n := by
  obtain ⟨s', _, hpre⟩ := (MeasurableSpace.measurableSet_comap).1 (hτ n)
  have hf : (fun i : Finset.Iic n => w i.1) = (fun i : Finset.Iic n => w' i.1) :=
    funext fun i => h _ (Finset.mem_Iic.1 i.2)
  have e1 : w ∈ {ω | τ ω ≤ (n : ℕ∞)} ↔ (fun i : Finset.Iic n => w i.1) ∈ s' := by
    rw [← hpre]; rfl
  have e2 : w' ∈ {ω | τ ω ≤ (n : ℕ∞)} ↔ (fun i : Finset.Iic n => w' i.1) ∈ s' := by
    rw [← hpre]; rfl
  simp only [Set.mem_setOf_eq] at e1 e2
  rw [e1, e2, hf]

lemma B_stop_local_lt {τ : (ℕ → S) → ℕ∞} (hτ : IsTrajStoppingTime τ) (n : ℕ) {w w' : ℕ → S}
    (h : ∀ v ≤ n, w v = w' v) : (n : ℕ∞) < τ w ↔ (n : ℕ∞) < τ w' := by
  rw [← not_le, ← not_le, B_stop_local_le hτ n h]

def B_stageZ (ρ : StageRule k S) (z : ℕ → Fin k → S) : ℕ → ℕ × Fin k
  | 0 => (0, ρ.arm 0 (fun j => z j))
  | t + 1 =>
    if (((t + 1 - (B_stageZ ρ z t).1 : ℕ)) : ℕ∞) <
        ρ.stop (B_stageZ ρ z t).1 (fun j => z j)
          (fun u => z ((B_stageZ ρ z t).1 + u) (B_stageZ ρ z t).2) then B_stageZ ρ z t
    else (t + 1, ρ.arm (t + 1) (fun j => z j))

lemma B_stageZ_zero (ρ : StageRule k S) (z : ℕ → Fin k → S) :
    B_stageZ ρ z 0 = (0, ρ.arm 0 (fun j => z j)) := rfl

lemma B_stageZ_succ (ρ : StageRule k S) (z : ℕ → Fin k → S) (t : ℕ) :
    B_stageZ ρ z (t + 1) =
      if (((t + 1 - (B_stageZ ρ z t).1 : ℕ)) : ℕ∞) <
        ρ.stop (B_stageZ ρ z t).1 (fun j => z j)
          (fun u => z ((B_stageZ ρ z t).1 + u) (B_stageZ ρ z t).2) then B_stageZ ρ z t
      else (t + 1, ρ.arm (t + 1) (fun j => z j)) := rfl

lemma B_stageZ_le (ρ : StageRule k S) (z : ℕ → Fin k → S) : ∀ t, (B_stageZ ρ z t).1 ≤ t
  | 0 => by simp [B_stageZ_zero]
  | t + 1 => by
    rw [B_stageZ_succ]
    split_ifs
    · exact (B_stageZ_le ρ z t).trans (Nat.le_succ t)
    · exact le_rfl

lemma B_stageZ_local (ρ : StageRule k S) (hst : ∀ m y, IsTrajStoppingTime (ρ.stop m y))
    {z z' : ℕ → Fin k → S} : ∀ t, (∀ v ≤ t, z v = z' v) → B_stageZ ρ z t = B_stageZ ρ z' t
  | 0, h => by
    simp only [B_stageZ_zero]
    congr 2
    funext j
    exact h j (by have := j.isLt; omega)
  | t + 1, h => by
    have ih := B_stageZ_local ρ hst t (fun v hv => h v (by omega))
    rw [B_stageZ_succ, B_stageZ_succ, ih]
    have hle := B_stageZ_le ρ z' t
    set st := B_stageZ ρ z' t
    have e1 : (fun j : Fin (st.1 + 1) => z j) = (fun j : Fin (st.1 + 1) => z' j) :=
      funext fun j => h j (by have := j.isLt; omega)
    have e2 : (fun j : Fin (t + 1 + 1) => z j) = (fun j : Fin (t + 1 + 1) => z' j) :=
      funext fun j => h j (by have := j.isLt; omega)
    rw [e1, e2]
    exact if_congr (B_stop_local_lt (hst _ _) (t + 1 - st.1)
      (w' := fun u => z' (st.1 + u) st.2) (fun v hv => by rw [h _ (by omega)])) rfl rfl

lemma B_stage_eq (ρ : StageRule k S) {n : ℕ} (h : MarkovBanditHistory k S n) :
    ∀ t, ρ.stage h t = B_stageZ ρ (stateAt h) t
  | 0 => rfl
  | t + 1 => by
    rw [B_stageZ_succ, ← B_stage_eq ρ h t]
    rfl


/-! ### The run of a selector on the stack -/

def B_C (σ : Selector k S) (ω : Fin k → ℕ → S) (t : ℕ) (j : Fin k) : ℕ :=
  cnt (actF σ ω t) j t

def B_Z (σ : Selector k S) (ω : Fin k → ℕ → S) (t : ℕ) : Fin k → S :=
  fun j => ω j (B_C σ ω t j)

lemma B_C_zero (σ : Selector k S) (ω : Fin k → ℕ → S) (j : Fin k) : B_C σ ω 0 j = 0 :=
  cnt_zero _ _

lemma B_C_succ (σ : Selector k S) (ω : Fin k → ℕ → S) (t : ℕ) (j : Fin k) :
    B_C σ ω (t + 1) j = B_C σ ω t j + if armAt σ ω t = j then 1 else 0 :=
  cnt_snoc_last (actF σ ω t) (armAt σ ω t) j

lemma B_cnt_prefix (σ : Selector k S) (ω : Fin k → ℕ → S) (t : ℕ) (j : Fin k) :
    ∀ d, cnt (actF σ ω (t + d)) j t = B_C σ ω t j
  | 0 => rfl
  | d + 1 => by
    show cnt (Fin.snoc (α := fun _ => Fin k) (actF σ ω (t + d)) _) j t = _
    rw [cnt_snoc_le _ _ _ (by omega)]
    exact B_cnt_prefix σ ω t j d

lemma B_stateAt (σ : Selector k S) (ω : Fin k → ℕ → S) {t n : ℕ} (htn : t ≤ n) :
    stateAt (histN (actF σ ω n) ω) t = B_Z σ ω t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htn
  funext j
  unfold stateAt
  split_ifs with h
  · show ω j (cnt (actF σ ω (t + d)) j t) = _
    rw [B_cnt_prefix]
    rfl
  · have : d = 0 := by omega
    subst this
    rfl

lemma B_armAt (ρ : StageRule k S) (hst : ∀ m y, IsTrajStoppingTime (ρ.stop m y))
    (ω : Fin k → ℕ → S) (t : ℕ) :
    armAt (ruleSel ρ) ω t = (B_stageZ ρ (B_Z (ruleSel ρ) ω) t).2 := by
  show (ρ.stage (histN (actF (ruleSel ρ) ω t) ω) t).2 = _
  rw [B_stage_eq, B_stageZ_local ρ hst t (fun v hv => B_stateAt _ ω hv)]

lemma B_roundR (σ : Selector k S) (r : S → ℝ) (ω : Fin k → ℕ → S) (t : ℕ) :
    roundR σ r ω t = r (B_Z σ ω t (armAt σ ω t)) := rfl

/-! ### The first stage -/

lemma B_Z0 (ρ : StageRule k S) (x : Fin k → S) (ω : Fin k → ℕ → S) (hω : ∀ j, ω j 0 = x j) :
    (fun j : Fin (0 + 1) => B_Z (ruleSel ρ) ω j) = fun _ => x := by
  funext j l
  have : (j : ℕ) = 0 := by omega
  rw [this]
  simp [B_Z, B_C_zero, hω]

lemma B_first (ρ : StageRule k S) (hst : ∀ m y, IsTrajStoppingTime (ρ.stop m y))
    (x : Fin k → S) (ω : Fin k → ℕ → S) (hω : ∀ j, ω j 0 = x j) (i : Fin k)
    (hi : ρ.arm 0 (fun _ => x) = i) :
    ∀ t, ((t : ℕ) : ℕ∞) < ρ.stop 0 (fun _ => x) (ω i) → ∀ u ≤ t,
      B_stageZ ρ (B_Z (ruleSel ρ) ω) u = (0, i) ∧
        ∀ j, B_C (ruleSel ρ) ω u j = if j = i then u else 0
  | 0, _, u, hu => by
    have : u = 0 := by omega
    subst this
    refine ⟨?_, fun j => ?_⟩
    · rw [B_stageZ_zero, B_Z0 ρ x ω hω, hi]
    · rw [B_C_zero]; split_ifs <;> rfl
  | t + 1, ht, u, hu => by
    have ht' : ((t : ℕ) : ℕ∞) < ρ.stop 0 (fun _ => x) (ω i) :=
      lt_of_le_of_lt (by exact_mod_cast Nat.le_succ t) ht
    have IH := B_first ρ hst x ω hω i hi t ht'
    rcases Nat.lt_or_ge u (t + 1) with hlt | hge
    · exact IH u (by omega)
    have hu' : u = t + 1 := by omega
    subst hu'
    have hA : armAt (ruleSel ρ) ω t = i := by
      rw [B_armAt ρ hst, (IH t le_rfl).1]
    have hC : ∀ j, B_C (ruleSel ρ) ω (t + 1) j = if j = i then t + 1 else 0 := by
      intro j
      rw [B_C_succ, (IH t le_rfl).2 j, hA]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    refine ⟨?_, hC⟩
    have hpath : ∀ v ≤ t + 1, B_Z (ruleSel ρ) ω (0 + v) i = ω i v := by
      intro v hv
      rw [zero_add]
      show ω i (B_C (ruleSel ρ) ω v i) = ω i v
      rcases Nat.lt_or_ge v (t + 1) with hlt | hge
      · rw [(IH v (by omega)).2 i, if_pos rfl]
      · have : v = t + 1 := by omega
        subst this
        rw [hC i, if_pos rfl]
    rw [B_stageZ_succ, (IH t le_rfl).1]
    dsimp only
    rw [B_Z0 ρ x ω hω, if_pos]
    rw [Nat.sub_zero, B_stop_local_lt (hst 0 _) (t + 1) hpath]
    exact ht

lemma B_fresh (ρ : StageRule k S) (hst : ∀ m y, IsTrajStoppingTime (ρ.stop m y))
    (x : Fin k → S) (ω : Fin k → ℕ → S) (hω : ∀ j, ω j 0 = x j) (i : Fin k)
    (hi : ρ.arm 0 (fun _ => x) = i) (s : ℕ) (hs : ρ.stop 0 (fun _ => x) (ω i) = s)
    (hs1 : 1 ≤ s) :
    B_stageZ ρ (B_Z (ruleSel ρ) ω) s = (s, ρ.arm s (fun j => B_Z (ruleSel ρ) ω j)) ∧
      (∀ j, B_C (ruleSel ρ) ω s j = if j = i then s else 0) ∧
      (∀ v < s, B_Z (ruleSel ρ) ω v = Function.update x i (ω i v)) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have ht' : ((t : ℕ) : ℕ∞) < ρ.stop 0 (fun _ => x) (ω i) := by
    rw [hs]; exact_mod_cast Nat.lt_succ_self t
  have IH := B_first ρ hst x ω hω i hi t ht'
  have hA : armAt (ruleSel ρ) ω t = i := by
    rw [B_armAt ρ hst, (IH t le_rfl).1]
  have hC : ∀ j, B_C (ruleSel ρ) ω (t + 1) j = if j = i then t + 1 else 0 := by
    intro j
    rw [B_C_succ, (IH t le_rfl).2 j, hA]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hpath : ∀ v ≤ t + 1, B_Z (ruleSel ρ) ω (0 + v) i = ω i v := by
    intro v hv
    rw [zero_add]
    show ω i (B_C (ruleSel ρ) ω v i) = ω i v
    rcases Nat.lt_or_ge v (t + 1) with hlt | hge
    · rw [(IH v (by omega)).2 i, if_pos rfl]
    · have : v = t + 1 := by omega
      subst this
      rw [hC i, if_pos rfl]
  refine ⟨?_, hC, fun v hv => ?_⟩
  · rw [B_stageZ_succ, (IH t le_rfl).1]
    dsimp only
    rw [B_Z0 ρ x ω hω, if_neg]
    rw [Nat.sub_zero, B_stop_local_lt (hst 0 _) (t + 1) hpath, hs]
    exact lt_irrefl _
  · funext j
    show ω j (B_C (ruleSel ρ) ω v j) = _
    rw [(IH v (by omega)).2 j]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hω]

/-! ### The shift after a fresh stage -/

lemma B_catPath (z : ℕ → Fin k → S) (s m : ℕ) :
    catPath (fun j : Fin s => z j) (fun j : Fin (m + 1) => z (s + j)) =
      fun j : Fin (s + m + 1) => z j := by
  funext j
  unfold catPath
  split_ifs with h
  · rfl
  · show z (s + ((j : ℕ) - s)) = z j
    congr 1
    omega

lemma B_shift (ρ : StageRule k S) (z : ℕ → Fin k → S) (s : ℕ)
    (hfresh : B_stageZ ρ z s = (s, ρ.arm s (fun j => z j))) :
    ∀ u, B_stageZ ρ z (s + u) =
      (s + (B_stageZ (shiftRule ρ s (fun j : Fin s => z j)) (fun v => z (s + v)) u).1,
        (B_stageZ (shiftRule ρ s (fun j : Fin s => z j)) (fun v => z (s + v)) u).2)
  | 0 => by
    rw [B_stageZ_zero]
    show B_stageZ ρ z s = _
    rw [hfresh]
    simp only [shiftRule]
    rw [B_catPath]
    rfl
  | u + 1 => by
    have ih := B_shift ρ z s hfresh u
    show B_stageZ ρ z (s + u + 1) = _
    rw [B_stageZ_succ, B_stageZ_succ (shiftRule ρ s _), ih]
    set st := B_stageZ (shiftRule ρ s (fun j : Fin s => z j)) (fun v => z (s + v)) u
    have e : (s + u + 1 - (s + st.1)) = u + 1 - st.1 := by omega
    have e2 : (fun v => z (s + st.1 + v) st.2) = fun v => z (s + (st.1 + v)) st.2 := by
      funext v; rw [add_assoc]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      apply h2
      simp only [shiftRule]
      rw [B_catPath, ← e2, ← e]
      exact h1
    · exfalso
      apply h1
      simp only [shiftRule] at h2
      rw [B_catPath, ← e2, ← e] at h2
      exact h2
    · simp only [shiftRule]
      rw [B_catPath]
      rfl

/-! ### The run after the first stage -/

lemma B_run_shift (ρ : StageRule k S) (hst : ∀ m y, IsTrajStoppingTime (ρ.stop m y))
    (x : Fin k → S) (ω : Fin k → ℕ → S) (hω : ∀ j, ω j 0 = x j) (i : Fin k)
    (hi : ρ.arm 0 (fun _ => x) = i) (s : ℕ) (hs : ρ.stop 0 (fun _ => x) (ω i) = s)
    (hs1 : 1 ≤ s) (u : ℕ) :
    B_Z (ruleSel (contRule ρ x i s (ω i))) (shiftStack s i ω) u = B_Z (ruleSel ρ) ω (s + u) ∧
      armAt (ruleSel (contRule ρ x i s (ω i))) (shiftStack s i ω) u =
        armAt (ruleSel ρ) ω (s + u) := by
  obtain ⟨hfr, hCs, hpre⟩ := B_fresh ρ hst x ω hω i hi s hs hs1
  set σ := ruleSel ρ with hσ
  set ρ' := contRule ρ x i s (ω i) with hρ'def
  set ω' := shiftStack s i ω with hω'
  have hst' : ∀ m y, IsTrajStoppingTime (ρ'.stop m y) := fun m y => hst _ _
  have hρ' : ρ' = shiftRule ρ s (fun j : Fin s => B_Z σ ω j) := by
    show shiftRule ρ s (fun v => Function.update x i (ω i v)) = _
    congr 1
    funext v
    exact (hpre v v.isLt).symm
  have hZ : ∀ v, (∀ j, B_C (ruleSel ρ') ω' v j + (if j = i then s else 0) =
      B_C σ ω (s + v) j) → B_Z (ruleSel ρ') ω' v = B_Z σ ω (s + v) := by
    intro v hv
    funext j
    have := hv j
    show ω' j (B_C (ruleSel ρ') ω' v j) = ω j (B_C σ ω (s + v) j)
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl] at this
      have e : ω' j = fun u => ω j (s + u) := by rw [hω']; simp [shiftStack]
      rw [e]
      dsimp only
      rw [← this, add_comm]
    · rw [if_neg hj, add_zero] at this
      have e : ω' j = ω j := by rw [hω']; simp [shiftStack, hj]
      rw [e, this]
  have hA : ∀ u, (∀ v ≤ u, ∀ j, B_C (ruleSel ρ') ω' v j + (if j = i then s else 0) =
      B_C σ ω (s + v) j) → armAt (ruleSel ρ') ω' u = armAt σ ω (s + u) := by
    intro u hu
    rw [B_armAt ρ' hst', B_armAt ρ hst, B_shift ρ (B_Z σ ω) s hfr u]
    dsimp only
    rw [B_stageZ_local ρ' hst' u (z' := fun v => B_Z σ ω (s + v))
      (fun v hv => hZ v (hu v hv)), hρ']
  have hQ : ∀ u, ∀ v ≤ u, ∀ j, B_C (ruleSel ρ') ω' v j + (if j = i then s else 0) =
      B_C σ ω (s + v) j := by
    intro u
    induction u with
    | zero =>
      intro v hv j
      obtain rfl : v = 0 := by omega
      rw [B_C_zero, zero_add, add_zero, hCs j]
    | succ u ih =>
      intro v hv j
      rcases Nat.lt_or_ge v (u + 1) with hlt | hge
      · exact ih v (by omega) j
      obtain rfl : v = u + 1 := by omega
      have hAu := hA u ih
      rw [B_C_succ, show s + (u + 1) = s + u + 1 from rfl, B_C_succ, hAu, ← ih u le_rfl j]
      rw [Nat.add_right_comm]
  exact ⟨hZ u (hQ u u le_rfl), hA u (hQ u)⟩

/-- Pathwise first-stage decomposition of the value of a staged policy: up to the end `τ` of the
first stage only the first-stage arm `i` is continued, and from then on the policy follows the
shifted rule on the stack in which arm `i` has been advanced by `τ` steps. -/
theorem pathV_first_stage (ρ : StageRule k S)
    (hρ : ∀ m y, IsPositiveStoppingTime (ρ.stop m y)) {r : S → ℝ} {M : ℝ}
    (hM : ∀ y, |r y| ≤ M) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : Fin k → S)
    (ω : Fin k → ℕ → S) (hω : ∀ j, ω j 0 = x j) :
    pathV (ruleSel ρ) r a ω =
      discountedStoppedSum a r (ρ.stop 0 (fun _ => x)) (ω (ρ.arm 0 (fun _ => x))) +
        discountPow a (ρ.stop 0 (fun _ => x) (ω (ρ.arm 0 (fun _ => x)))) *
          pathV (ruleSel (contRule ρ x (ρ.arm 0 (fun _ => x))
              (ρ.stop 0 (fun _ => x) (ω (ρ.arm 0 (fun _ => x)))).toNat
              (ω (ρ.arm 0 (fun _ => x))))) r a
            (shiftStack (ρ.stop 0 (fun _ => x) (ω (ρ.arm 0 (fun _ => x)))).toNat
              (ρ.arm 0 (fun _ => x)) ω) := by
  have hst : ∀ m y, IsTrajStoppingTime (ρ.stop m y) := fun m y => (hρ m y).1
  set i := ρ.arm 0 (fun _ => x) with hi
  set τ := ρ.stop 0 (fun _ => x) with hτdef
  have hsum : ∀ (σ : Selector k S) ω, Summable (fun t => a ^ t * roundR σ r ω t) := by
    intro σ ω
    refine Summable.of_norm_bounded (g := fun t => M * a ^ t)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left M) (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg ha0 t)
  have hlt : ∀ t, ((t : ℕ) : ℕ∞) < τ (ω i) → roundR (ruleSel ρ) r ω t = r (ω i t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := B_first ρ hst x ω hω i hi.symm t ht t le_rfl
    rw [B_roundR, B_armAt ρ hst, h1]
    show r (ω i (B_C (ruleSel ρ) ω t i)) = _
    rw [h2 i, if_pos rfl]
  by_cases hT : τ (ω i) = ⊤
  · rw [hT, show discountPow a ⊤ = 0 from rfl, zero_mul, add_zero]
    unfold pathV discountedStoppedSum
    refine tsum_congr fun t => ?_
    rw [hT, if_pos (ENat.coe_lt_top t), hlt t (by rw [hT]; exact ENat.coe_lt_top t)]
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 hT
    have hs1 : 1 ≤ s := by
      have : 1 ≤ τ (ω i) := (hρ 0 (fun _ => x)).2 (ω i)
      rw [← hs] at this
      exact_mod_cast this
    have hrun := B_run_shift ρ hst x ω hω i hi.symm s hs.symm hs1
    unfold pathV discountedStoppedSum
    rw [← hs, ENat.toNat_coe, show discountPow a (s : ℕ∞) = a ^ s from rfl,
      ← (hsum (ruleSel ρ) ω).sum_add_tsum_nat_add s]
    congr 1
    · rw [tsum_eq_sum (s := Finset.range s)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have ht' : t < s := Finset.mem_range.1 ht
        rw [if_pos (by exact_mod_cast ht'), hlt t (by rw [← hs]; exact_mod_cast ht')]
      · intro t ht
        have ht' : ¬ t < s := fun h => ht (Finset.mem_range.2 h)
        rw [if_neg (by exact_mod_cast ht')]
    · rw [← tsum_mul_left]
      refine tsum_congr fun u => ?_
      rw [add_comm u s, pow_add, B_roundR, B_roundR, (hrun u).1, (hrun u).2]
      ring

end FSReg


set_option autoImplicit false

open MeasureTheory ProbabilityTheory ENNReal Finset BanditAlgorithm Preorder

namespace FSReg

variable {S : Type*} [MeasurableSpace S] {k : ℕ}

/-- single chain Markov property at time `s`, lintegral form -/
lemma C_chain_markov [Countable S] [MeasurableSingletonClass S] (P : Kernel S S)
    [IsMarkovKernel P] (x : S) (s : ℕ)
    (H : (Fin (s + 1) → S) → (ℕ → S) → ℝ≥0∞) (hH : ∀ p, Measurable (H p)) :
    ∫⁻ w, H (fun v => w v) (fun u => w (s + u)) ∂markovChainMeasure P x =
      ∫⁻ w, ∫⁻ w'', H (fun v => w v) w'' ∂markovChainMeasure P (w s)
        ∂markovChainMeasure P x := by
  let conv : (Π _i : Iic s, S) → (Fin (s + 1) → S) :=
    fun z v => z ⟨v, mem_Iic.2 (Nat.lt_succ_iff.1 v.2)⟩
  let x0 : Π _i : Iic 0, S := fun _ => x
  have hpt := Kernel.partialTraj_compProd_traj (X := fun _ : ℕ => S) (κ := markovChainStep P) (Nat.zero_le s) x0
  have hsm : Measurable (fun y : ℕ → S => fun u => y (s + u)) :=
    measurable_pi_lambda _ fun u => measurable_pi_apply (s + u)
  let F : (Π _i : Iic s, S) × (ℕ → S) → ℝ≥0∞ := fun q => H (conv q.1) (fun u => q.2 (s + u))
  have hF : Measurable F := by
    refine measurable_from_prod_countable_right fun z => ?_
    exact (hH (conv z)).comp hsm
  let Φ : (Π _i : Iic s, S) → ℝ≥0∞ := fun z =>
    ∫⁻ w'', H (conv z) w'' ∂markovChainMeasure P (z ⟨s, mem_Iic.2 le_rfl⟩)
  have hΦ : Measurable Φ := measurable_of_countable _
  have hfr : Measurable (frestrictLe (π := fun _ : ℕ => S) s) := measurable_frestrictLe s
  have hpair : Measurable (fun w : ℕ → S => (frestrictLe (π := fun _ : ℕ => S) s w, w)) :=
    hfr.prodMk measurable_id
  rw [chain_eq]
  calc ∫⁻ w : ℕ → S, H (fun v => w (v : ℕ)) (fun u => w (s + u)) ∂Kernel.traj (X := fun _ : ℕ => S) (markovChainStep P) 0 x0
      = ∫⁻ q : (Π _i : Iic s, S) × (ℕ → S), F q ∂((Kernel.traj (X := fun _ : ℕ => S) (markovChainStep P) 0 x0).map
          (fun w => (frestrictLe s w, w))) := by
        rw [lintegral_map hF hpair]
        rfl
    _ = ∫⁻ z : (Π _i : Iic s, S), ∫⁻ y, F (z, y) ∂Kernel.traj (X := fun _ : ℕ => S) (markovChainStep P) s z
          ∂Kernel.partialTraj (X := fun _ : ℕ => S) (markovChainStep P) 0 s x0 := by
        rw [← hpt, Measure.lintegral_compProd hF]
    _ = ∫⁻ z : (Π _i : Iic s, S), Φ z ∂Kernel.partialTraj (X := fun _ : ℕ => S) (markovChainStep P) 0 s x0 := by
        refine lintegral_congr fun z => ?_
        have hsh := MarkovChainCLT.traj_map_shift_eq_comap P s
        have h2 : (Kernel.traj (X := fun _ : ℕ => S) (markovChainStep P) s z).map (fun ω : ℕ → S => fun n => ω (s + n))
            = markovChainMeasure P (z ⟨s, mem_Iic.2 le_rfl⟩) := by
          have := DFunLike.congr_fun hsh z
          rw [Kernel.map_apply _ hsm,
            Kernel.comap_apply, markovChainKernel_apply] at this
          exact this
        show ∫⁻ y : ℕ → S, H (conv z) (fun u => y (s + u)) ∂_ = _
        rw [← lintegral_map (hH _) hsm, h2]
    _ = ∫⁻ z : (Π _i : Iic s, S), Φ z ∂((Kernel.traj (X := fun _ : ℕ => S) (markovChainStep P) 0 x0).map (frestrictLe s)) := by
        rw [← Kernel.map_apply _ hfr, Kernel.traj_map_frestrictLe]
    _ = _ := by
        rw [lintegral_map hΦ hfr]
        rfl

/-- the stack as a product of arm `i` and the other arms -/
lemma C_stack_eq {n : ℕ} (P : Kernel S S) [IsMarkovKernel P] (z : Fin (n + 1) → S) (i : Fin (n + 1)) :
    stack P z = ((markovChainMeasure P (z i)).prod
        (Measure.pi fun j => markovChainMeasure P (z (i.succAbove j)))).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ → S) i).symm := by
  have hmp := measurePreserving_piFinSuccAbove (fun j => markovChainMeasure P (z j)) i
  unfold stack
  rw [← hmp.map_eq, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp

omit [MeasurableSpace S] in
lemma C_shift_insert {n : ℕ} (s : ℕ) (i : Fin (n + 1)) (w : ℕ → S)
    (z : Fin n → ℕ → S) :
    shiftStack s i (Fin.insertNth (α := fun _ => ℕ → S) i w z) =
      Fin.insertNth (α := fun _ => ℕ → S) i (fun u => w (s + u)) z := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
  · simp [shiftStack]
  · simp [shiftStack]

/-- Markov property for the stack, lintegral form. -/
lemma C_stack_markov_lint [Countable S] [MeasurableSingletonClass S] (P : Kernel S S)
    [IsMarkovKernel P] (x : Fin k → S) (i : Fin k) (s : ℕ)
    (G : (Fin (s + 1) → S) → (Fin k → ℕ → S) → ℝ≥0∞) (hG : ∀ p, Measurable (G p)) :
    ∫⁻ ω, G (fun v => ω i v) (shiftStack s i ω) ∂stack P x =
      ∫⁻ w, ∫⁻ ω', G (fun v => w v) ω' ∂stack P (Function.update x i (w s))
        ∂markovChainMeasure P (x i) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.isLt; omega⟩
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ → S) i with he
  set Q : Measure (Fin n → ℕ → S) := Measure.pi fun j => markovChainMeasure P (x (i.succAbove j))
    with hQ
  have hsymm : ∀ (w : ℕ → S) z, e.symm (w, z) = Fin.insertNth (α := fun _ => ℕ → S) i w z :=
    fun w z => rfl
  have hins : ∀ w : ℕ → S, Measurable (fun z : Fin n → ℕ → S =>
      Fin.insertNth (α := fun _ => ℕ → S) i w z) := fun w =>
    e.symm.measurable.comp (measurable_const.prodMk measurable_id)
  -- the inner function
  let Hf : (Fin (s + 1) → S) → (ℕ → S) → ℝ≥0∞ := fun p w'' =>
    ∫⁻ z, G p (Fin.insertNth (α := fun _ => ℕ → S) i w'' z) ∂Q
  have hHf : ∀ p, Measurable (Hf p) := fun p => by
    refine Measurable.lintegral_prod_right' (f := fun q : (ℕ → S) × (Fin n → ℕ → S) =>
      G p (Fin.insertNth (α := fun _ => ℕ → S) i q.1 q.2)) ?_
    exact (hG p).comp e.symm.measurable
  have hrs : Measurable (fun ω : Fin (n + 1) → ℕ → S => (fun v : Fin (s + 1) => ω i v)) :=
    measurable_pi_lambda _ fun v => (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hLm : Measurable (fun ω : Fin (n + 1) → ℕ → S =>
      G (fun v : Fin (s + 1) => ω i v) (shiftStack s i ω)) := by
    have h1 : Measurable (fun q : (Fin (s + 1) → S) × (Fin (n + 1) → ℕ → S) =>
        G q.1 (shiftStack s i q.2)) := by
      refine measurable_from_prod_countable_right fun p => (hG p).comp ?_
      unfold shiftStack
      refine measurable_pi_lambda _ fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact measurable_pi_lambda _ fun u => (measurable_pi_apply _).comp (measurable_pi_apply j)
      · simp only [Function.update_of_ne hj]
        exact measurable_pi_apply j
    exact h1.comp (hrs.prodMk measurable_id)
  rw [C_stack_eq P x i, lintegral_map hLm e.symm.measurable,
    lintegral_prod (fun a => G (fun v : Fin (s + 1) => e.symm a i v) (shiftStack s i (e.symm a)))
      (hLm.comp e.symm.measurable).aemeasurable]
  simp only [hsymm, Fin.insertNth_apply_same, C_shift_insert]
  have := C_chain_markov P (x i) s Hf hHf
  refine this.trans (lintegral_congr fun w => ?_)
  rw [C_stack_eq P (Function.update x i (w s)) i]
  have hQ' : (Measure.pi fun j => markovChainMeasure P (Function.update x i (w s) (i.succAbove j)))
      = Q := by
    rw [hQ]; congr; funext j; rw [Function.update_of_ne (Fin.succAbove_ne i j)]
  rw [hQ', Function.update_self, lintegral_map (hG _) e.symm.measurable,
    lintegral_prod (fun a => G (fun v : Fin (s + 1) => w v) (e.symm a))
      ((hG _).comp e.symm.measurable).aemeasurable]
  rfl

lemma C_int_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ a, |f a| ≤ C) :
    ∫ a, f a ∂μ = (∫⁻ a, ENNReal.ofReal (f a + C) ∂μ).toReal - C := by
  have hnn : ∀ a, 0 ≤ f a + C := fun a => by
    have := neg_abs_le (f a); linarith [hb a]
  have hint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]; exact hb a)
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) (hf.add_const C).aestronglyMeasurable,
    integral_add hint (integrable_const C)]
  simp

/-- Markov property at the fixed time `s` for arm `i` of the stack. -/
theorem C_stack_markov [Countable S] [MeasurableSingletonClass S] (P : Kernel S S)
    [IsMarkovKernel P] (x : Fin k → S) (i : Fin k) (s : ℕ)
    (G : (Fin (s + 1) → S) → (Fin k → ℕ → S) → ℝ) (hG : ∀ p, Measurable (G p)) (C : ℝ)
    (hGb : ∀ p ω, |G p ω| ≤ C) :
    ∫ ω, G (fun v => ω i v) (shiftStack s i ω) ∂stack P x =
      ∫ w, ∫ ω', G (fun v => w v) ω' ∂stack P (Function.update x i (w s))
        ∂markovChainMeasure P (x i) := by
  have hrs : Measurable (fun ω : Fin k → ℕ → S => (fun v : Fin (s + 1) => ω i v)) :=
    measurable_pi_lambda _ fun v => (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hsh : Measurable (shiftStack (S := S) s i) := by
    unfold shiftStack
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_pi_lambda _ fun u => (measurable_pi_apply _).comp (measurable_pi_apply j)
    · simp only [Function.update_of_ne hj]
      exact measurable_pi_apply j
  have hLm : Measurable (fun ω : Fin k → ℕ → S =>
      G (fun v : Fin (s + 1) => ω i v) (shiftStack s i ω)) := by
    have h1 : Measurable (fun q : (Fin (s + 1) → S) × (Fin k → ℕ → S) =>
        G q.1 (shiftStack s i q.2)) :=
      measurable_from_prod_countable_right fun p => (hG p).comp hsh
    exact h1.comp (hrs.prodMk measurable_id)
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (Fin (s + 1) → S) → ℝ, Ψ = fun p =>
      ∫ ω', G p ω' ∂stack P (Function.update x i (p (Fin.last s))) := ⟨_, rfl⟩
  have hΨ : Measurable Ψ := measurable_of_countable _
  have hΨb : ∀ p, |Ψ p| ≤ C := fun p => by
    rw [hΨdef]
    have := norm_integral_le_of_norm_le_const (μ := stack P (Function.update x i (p (Fin.last s))))
      (f := G p) (C := C) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hGb p ω)
    simpa [Real.norm_eq_abs] using this
  have hR : (fun w : ℕ → S => ∫ ω', G (fun v : Fin (s + 1) => w v) ω'
      ∂stack P (Function.update x i (w s))) = fun w => Ψ (fun v : Fin (s + 1) => w v) := by
    rw [hΨdef]; rfl
  have hrs1 : Measurable (fun w : ℕ → S => (fun v : Fin (s + 1) => w v)) :=
    measurable_pi_lambda _ fun v => measurable_pi_apply _
  rw [hR, C_int_eq _ _ hLm C (fun ω => hGb _ _),
    C_int_eq (markovChainMeasure P (x i)) (fun w : ℕ → S => Ψ (fun v : Fin (s + 1) => w v))
      (hΨ.comp hrs1) C (fun w => hΨb _)]
  congr 2
  rw [C_stack_markov_lint P x i s (fun p ω => ENNReal.ofReal (G p ω + C))
    (fun p => ENNReal.measurable_ofReal.comp ((hG p).add_const C))]
  refine lintegral_congr fun w => ?_
  show _ = ENNReal.ofReal (Ψ (fun v : Fin (s + 1) => w v) + C)
  rw [hΨdef]
  simp only [Fin.val_last]
  rw [C_int_eq (stack P (Function.update x i (w s))) (G (fun v : Fin (s + 1) => w v)) (hG _) C
    (fun ω => hGb _ _), sub_add_cancel, ENNReal.ofReal_toReal]
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * C)) ?_
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (?_ : G _ ω + C ≤ 2 * C)).trans ?_
    · have := le_abs_self (G (fun v : Fin (s + 1) => w v) ω); linarith [hGb (fun v : Fin (s + 1) => w v) ω]
    · simp

/-- Markov property at the fixed time `s` for arm `i` of the stack: given the first `s + 1` states
of arm `i`, the stack in which arm `i` is advanced by `s` steps is distributed as a fresh stack
started from `x` with the state of arm `i` replaced by its state at time `s`. -/
theorem stack_markov [Countable S] [MeasurableSingletonClass S] (P : Kernel S S)
    [IsMarkovKernel P] (x : Fin k → S) (i : Fin k) (s : ℕ)
    (G : (Fin (s + 1) → S) → (Fin k → ℕ → S) → ℝ) (hG : ∀ p, Measurable (G p)) (C : ℝ)
    (hGb : ∀ p ω, |G p ω| ≤ C) :
    ∫ ω, G (fun v => ω i v) (shiftStack s i ω) ∂stack P x =
      ∫ w, ∫ ω', G (fun v => w v) ω' ∂stack P (Function.update x i (w s))
        ∂markovChainMeasure P (x i) :=
  C_stack_markov P x i s G hG C hGb

end FSReg


set_option autoImplicit false

open MeasureTheory ProbabilityTheory ENNReal Finset BanditAlgorithm AllocationIndices
open AllocationIndices.Freezing

namespace FSReg

variable {S : Type*} [MeasurableSpace S] {k : ℕ}

lemma D_shiftRule_isEpsIndexStar (P : Kernel S S) [IsMarkovKernel P] {r : S → ℝ} {a ε : ℝ}
    {ρ : StageRule k S} (hρ : ρ.IsEpsIndexStar P r a ε) (s : ℕ) (pre : Fin s → Fin k → S) :
    (shiftRule ρ s pre).IsEpsIndexStar P r a ε := by
  intro m y
  obtain ⟨h1, h2⟩ := hρ (s + m) (catPath pre y)
  have hl : catPath pre y (Fin.last (s + m)) = y (Fin.last m) := by
    unfold catPath
    rw [dif_neg (by simp)]
    congr 1
    ext
    simp
  refine ⟨h1, fun j => ?_⟩
  have := h2 j
  rw [hl] at this
  exact this

lemma D_detPolicy_sel [Countable S] [MeasurableSingletonClass S] (σ : Selector k S) (n : ℕ)
    (h : MarkovBanditHistory k S n) : ((detPolicy σ).select n) h {σ n h} = 1 := by
  simp [detPolicy, Kernel.deterministic_apply]

lemma D_measurable_stop {τ : (ℕ → S) → ℕ∞} (hτ : IsTrajStoppingTime τ) : Measurable τ := by
  have hle : ∀ n : ℕ, MeasurableSet {ω | τ ω ≤ (n : ℕ∞)} := by
    intro n
    have hF : trajectoryFiltration S n ≤ MeasurableSpace.pi := by
      apply Measurable.comap_le
      exact measurable_pi_lambda _ fun i ↦ measurable_pi_apply _
    exact hF _ (hτ n)
  apply measurable_to_countable'
  intro m
  induction m using ENat.recTopCoe with
  | top =>
    have : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_setOf_eq, not_exists]
      induction τ ω using ENat.recTopCoe with
      | top => simp
      | coe j =>
        simp only [ENat.coe_ne_top, false_iff, not_forall, not_not]
        exact ⟨j, le_rfl⟩
    rw [this]
    exact (MeasurableSet.iUnion hle).compl
  | coe n =>
    have : τ ⁻¹' {(n : ℕ∞)} =
        {ω | τ ω ≤ (n : ℕ∞)} ∩ ⋂ m : ℕ, ⋂ (_ : m < n), {ω | τ ω ≤ (m : ℕ∞)}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter, Set.mem_compl_iff]
      induction τ ω using ENat.recTopCoe with
      | top => simp
      | coe j =>
        simp only [Nat.cast_inj, Nat.cast_le]
        constructor
        · rintro rfl; exact ⟨le_rfl, fun m hm h => by omega⟩
        · rintro ⟨h1, h2⟩
          by_contra hne
          exact h2 j (by omega) le_rfl
    rw [this]
    exact (hle n).inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ (hle m).compl)

/-- Stopping-time locality: `τ ≤ n` is decided by the first `n + 1` coordinates. -/
lemma D_stop_le_iff {τ : (ℕ → S) → ℕ∞} (hτ : IsTrajStoppingTime τ) (n : ℕ) {w w' : ℕ → S}
    (h : ∀ v ≤ n, w v = w' v) : τ w ≤ n ↔ τ w' ≤ n := by
  obtain ⟨A, _, hA⟩ := hτ n
  have e : (fun (i : Finset.Iic n) ↦ w i.1) = (fun (i : Finset.Iic n) ↦ w' i.1) := by
    funext i; exact h i.1 (Finset.mem_Iic.1 i.2)
  have h1 : w ∈ {ω | τ ω ≤ (n : ℕ∞)} ↔ w' ∈ {ω | τ ω ≤ (n : ℕ∞)} := by
    rw [← hA]
    simp only [Set.mem_preimage]
    rw [e]
  exact h1

lemma D_stop_eq_iff {τ : (ℕ → S) → ℕ∞} (hτ : IsTrajStoppingTime τ) (s : ℕ) {w w' : ℕ → S}
    (h : ∀ v ≤ s, w v = w' v) : τ w = s ↔ τ w' = s := by
  have key : ∀ u u' : ℕ → S, (∀ v ≤ s, u v = u' v) → τ u = s → τ u' = s := by
    intro u u' huu' hu
    have hle : τ u' ≤ s := (D_stop_le_iff hτ s huu').1 hu.le
    have hnot : ∀ m < s, ¬ τ u' ≤ m := by
      intro m hm hle'
      have := (D_stop_le_iff hτ m (fun v hv => huu' v (by omega))).2 hle'
      rw [hu] at this
      exact absurd (by exact_mod_cast this : s ≤ m) (by omega)
    induction hτ' : τ u' using ENat.recTopCoe with
    | top => rw [hτ'] at hle; simp at hle
    | coe j =>
      rw [hτ'] at hle hnot
      have hj : j ≤ s := by exact_mod_cast hle
      by_contra hne
      have hjs : j < s := by
        rcases lt_or_eq_of_le hj with h' | h'
        · exact h'
        · exact absurd (by rw [h']) hne
      exact hnot j hjs le_rfl
  exact ⟨key w w' h, key w' w (fun v hv => (h v hv).symm)⟩

lemma D_measurable_shiftStack (s : ℕ) (i : Fin k) :
    Measurable (shiftStack (S := S) s i) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    have : (fun ω : Fin k → ℕ → S => shiftStack s j ω j) = fun ω => fun u => ω j (s + u) := by
      funext ω; simp [shiftStack]
    rw [this]
    exact measurable_pi_lambda _ fun u => (measurable_pi_apply _).comp (measurable_pi_apply j)
  · have : (fun ω : Fin k → ℕ → S => shiftStack s i ω j) = fun ω => ω j := by
      funext ω; simp [shiftStack, Function.update_of_ne hj]
    rw [this]
    exact measurable_pi_apply j

lemma D_measurable_restr (s : ℕ) : Measurable (fun w : ℕ → S => fun v : Fin (s + 1) => w v) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- Extension of a finite path by its last value. -/
def D_ext {s : ℕ} (p : Fin (s + 1) → S) : ℕ → S := fun v => p ⟨min v s, by omega⟩

lemma D_ext_restr {s : ℕ} (w : ℕ → S) (v : ℕ) (hv : v ≤ s) :
    D_ext (fun u : Fin (s + 1) => w u) v = w v := by
  simp [D_ext, min_eq_left hv]

/-- A tsum of measurable real functions that is summable everywhere is measurable. -/
lemma D_measurable_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hs : ∀ x, Summable fun n => f n x) :
    Measurable fun x => ∑' n, f n x := by
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ Finset.range N, f n x)
    (fun N => Finset.measurable_sum _ fun n _ => hf n) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (hs x).hasSum.tendsto_sum_nat


lemma D_meas_of_dep [Countable S] [MeasurableSingletonClass S] {β : Type*} [MeasurableSpace β]
    (N : ℕ) (F : (ℕ → S) → β) (hF : ∀ w, F w = F (D_ext (fun v : Fin (N + 1) => w v))) :
    Measurable F := by
  have : F = (fun p => F (D_ext p)) ∘ (fun w : ℕ → S => fun v : Fin (N + 1) => w v) :=
    funext hF
  rw [this]
  exact (measurable_of_countable _).comp (D_measurable_restr N)

lemma D_integral_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {f : ℕ → α → ℝ} (hf : ∀ s, Measurable (f s)) {C : ℝ}
    (hC0 : 0 ≤ C) (hb : ∀ s x, |f s x| ≤ a ^ s * C) :
    ∫ x, ∑' s, f s x ∂μ = ∑' s, ∫ x, f s x ∂μ := by
  refine integral_tsum (fun s => (hf s).aestronglyMeasurable) ?_
  have hC : ∀ s, 0 ≤ a ^ s * C := fun s => mul_nonneg (pow_nonneg ha0 s) hC0
  have hsum : Summable fun s : ℕ => a ^ s * C :=
    (summable_geometric_of_lt_one ha0 ha1).mul_right C
  refine ne_top_of_le_ne_top (b := ∑' s : ℕ, ENNReal.ofReal (a ^ s * C)) ?_ ?_
  · rw [← ENNReal.ofReal_tsum_of_nonneg hC hsum]; exact ENNReal.ofReal_ne_top
  · refine ENNReal.tsum_le_tsum fun s => ?_
    calc ∫⁻ x, ‖f s x‖ₑ ∂μ ≤ ∫⁻ _x, ENNReal.ofReal (a ^ s * C) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hb s x)
      _ = ENNReal.ofReal (a ^ s * C) := by simp

lemma D_discountPow_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (m : ℕ∞) :
    0 ≤ discountPow a m ∧ discountPow a m ≤ 1 := by
  induction m using ENat.recTopCoe with
  | top => exact ⟨le_rfl, zero_le_one⟩
  | coe n =>
    show 0 ≤ a ^ n ∧ a ^ n ≤ 1
    exact ⟨pow_nonneg ha0.le n, pow_le_one₀ ha0.le ha1.le⟩

lemma D_abs_dss_le {r : S → ℝ} {M : ℝ} (hM : ∀ y, |r y| ≤ M) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) (τ : (ℕ → S) → ℕ∞) (w : ℕ → S) :
    |discountedStoppedSum a r τ w| ≤ M / (1 - a) := by
  have hgeo : HasSum (fun t : ℕ ↦ M * a ^ t) (M * (1 - a)⁻¹) :=
    (hasSum_geometric_of_lt_one ha0 ha1).mul_left M
  have := tsum_of_norm_bounded hgeo
    (f := fun t : ℕ ↦ if (t : ℕ∞) < τ w then a ^ t * r (w t) else 0) (fun t ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 t), mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg ha0 t)
      · simp only [norm_zero]
        exact mul_nonneg ((abs_nonneg _).trans (hM (w 0))) (pow_nonneg ha0 t))
  unfold discountedStoppedSum
  rw [div_eq_mul_inv]
  simpa [Real.norm_eq_abs] using this

lemma D_measurable_dss [Countable S] [MeasurableSingletonClass S] {r : S → ℝ} {M : ℝ}
    (hM : ∀ y, |r y| ≤ M) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {τ : (ℕ → S) → ℕ∞}
    (hτ : Measurable τ) : Measurable (discountedStoppedSum a r τ) := by
  unfold discountedStoppedSum
  refine D_measurable_tsum (fun t => ?_) (fun w => ?_)
  · refine Measurable.ite ?_ (measurable_const.mul ((measurable_of_countable r).comp
      (measurable_pi_apply t))) measurable_const
    exact hτ (Set.to_countable {n : ℕ∞ | (t : ℕ∞) < n}).measurableSet
  · refine Summable.of_norm_bounded (g := fun t : ℕ => M * a ^ t)
      ((summable_geometric_of_lt_one ha0 ha1).mul_left M) (fun t => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ha0 t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg ha0 t)
    · simp only [norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hM (w 0))) (pow_nonneg ha0 t)

lemma D_contRule_ext (ρ : StageRule k S) (x : Fin k → S) (i : Fin k) (N : ℕ) (w : ℕ → S) :
    contRule ρ x i N (D_ext (fun v : Fin (N + 1) => w v)) = contRule ρ x i N w := by
  unfold contRule
  congr 1
  funext v
  rw [D_ext_restr w v v.2.le]

theorem D_first_stage [Countable S] [MeasurableSingletonClass S] (P : Kernel S S)
    [IsMarkovKernel P] {r : S → ℝ}
    (hr : BoundedReward r) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ}
    (ρ : StageRule k S) (hρ : ρ.IsEpsIndexStar P r a ε) (π : MarkovBanditPolicy k S)
    (hπ : ∀ (n : ℕ) (h : MarkovBanditHistory k S n), (π.select n) h {ρ.prescribedArm h} = 1)
    (x : Fin k → S) :
    ∃ π' : (ℕ → S) → MarkovBanditPolicy k S,
      (∀ ω, IsEpsIndexStarPolicy P r a ε (π' ω)) ∧
      Integrable (fun ω ↦ discountPow a (ρ.stop 0 (fun _ ↦ x) ω) *
          markovBanditDiscountedValue P r a (π' ω)
            (Function.update x (ρ.arm 0 (fun _ ↦ x)) (ω (ρ.stop 0 (fun _ ↦ x) ω).toNat)))
        (markovChainMeasure P (x (ρ.arm 0 (fun _ ↦ x)))) ∧
      markovBanditDiscountedValue P r a π x =
        stoppedReward P r a (ρ.stop 0 (fun _ ↦ x)) (x (ρ.arm 0 (fun _ ↦ x))) +
          ∫ ω, discountPow a (ρ.stop 0 (fun _ ↦ x) ω) *
              markovBanditDiscountedValue P r a (π' ω)
                (Function.update x (ρ.arm 0 (fun _ ↦ x)) (ω (ρ.stop 0 (fun _ ↦ x) ω).toNat))
            ∂markovChainMeasure P (x (ρ.arm 0 (fun _ ↦ x))) := by
  obtain ⟨M0, hM0⟩ := hr
  set M := max M0 0 with hMdef
  have hM : ∀ y, |r y| ≤ M := fun y => (hM0 y).trans (le_max_left _ _)
  have hMnn : 0 ≤ M := le_max_right _ _
  have h1a : 0 < 1 - a := by linarith
  set B := M / (1 - a) with hBdef
  have hBnn : 0 ≤ B := div_nonneg hMnn h1a.le
  set i := ρ.arm 0 (fun _ => x) with hi
  set τ := ρ.stop 0 (fun _ => x) with hτdef
  have hτ : IsPositiveStoppingTime τ := (hρ 0 _).1
  have hτm : Measurable τ := D_measurable_stop hτ.1
  have hρs : ∀ m y, IsPositiveStoppingTime (ρ.stop m y) := fun m y => (hρ m y).1
  set π' : (ℕ → S) → MarkovBanditPolicy k S :=
    fun w => detPolicy (ruleSel (contRule ρ x i (τ w).toNat w)) with hπ'def
  have hdetV : ∀ (σ : Selector k S) y, markovBanditDiscountedValue P r a (detPolicy σ) y =
      ∫ ω, pathV σ r a ω ∂stack P y :=
    fun σ y => det_value_eq P hM ha0.le ha1 _ σ (D_detPolicy_sel σ) y
  have hpb : ∀ (σ : Selector k S) ω, |pathV σ r a ω| ≤ B :=
    fun σ ω => abs_pathV_le hM ha0.le ha1 σ ω
  have hVb : ∀ (σ : Selector k S) y, |markovBanditDiscountedValue P r a (detPolicy σ) y| ≤ B := by
    intro σ y
    rw [hdetV]
    have := norm_integral_le_of_norm_le_const (μ := stack P y) (f := pathV σ r a) (C := B)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hpb σ ω)
    simpa [Real.norm_eq_abs, probReal_univ] using this
  -- the continuation integrand
  set g : (ℕ → S) → ℝ := fun w => discountPow a (τ w) *
      markovBanditDiscountedValue P r a (π' w) (Function.update x i (w (τ w).toNat)) with hgdef
  have hgm : Measurable g := by
    let F : (ℕ → S) × ℕ∞ → ℝ := fun q => discountPow a q.2 *
      markovBanditDiscountedValue P r a (detPolicy (ruleSel (contRule ρ x i q.2.toNat q.1)))
        (Function.update x i (q.1 q.2.toNat))
    have hF : Measurable F := by
      refine measurable_from_prod_countable_left fun n => ?_
      refine D_meas_of_dep n.toNat _ fun w => ?_
      simp only [F]
      rw [D_contRule_ext, D_ext_restr w _ le_rfl]
    exact hF.comp (measurable_id.prodMk hτm)
  have hgb : ∀ w, |g w| ≤ B := by
    intro w
    simp only [g, abs_mul]
    obtain ⟨h0, h1⟩ := D_discountPow_bounds ha0 ha1 (τ w)
    rw [abs_of_nonneg h0]
    calc discountPow a (τ w) * _ ≤ 1 * B :=
          mul_le_mul h1 (hVb _ _) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have hgint : Integrable g (markovChainMeasure P (x i)) :=
    Integrable.of_bound hgm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hgb w)
  refine ⟨π', fun w => ⟨_, D_shiftRule_isEpsIndexStar P hρ _ _,
    fun n h => D_detPolicy_sel _ n h⟩, hgint, ?_⟩
  have hV0 : markovBanditDiscountedValue P r a π x = ∫ ω, pathV (ruleSel ρ) r a ω ∂stack P x :=
    det_value_eq P hM ha0.le ha1 π (ruleSel ρ) hπ x
  set f2 : (Fin k → ℕ → S) → ℝ := fun ω => discountPow a (τ (ω i)) *
      pathV (ruleSel (contRule ρ x i (τ (ω i)).toNat (ω i))) r a
        (shiftStack (τ (ω i)).toNat i ω) with hf2def
  have hsplit : ∀ᵐ ω ∂stack P x,
      pathV (ruleSel ρ) r a ω = discountedStoppedSum a r τ (ω i) + f2 ω :=
    (stack_ae_zero P x).mono fun ω hω => pathV_first_stage ρ hρs hM ha0.le ha1 x ω hω
  set G : (s : ℕ) → (Fin (s + 1) → S) → (Fin k → ℕ → S) → ℝ := fun s p ω' =>
    if τ (D_ext p) = s then a ^ s * pathV (ruleSel (contRule ρ x i s (D_ext p))) r a ω' else 0
    with hGdef
  set f : ℕ → (Fin k → ℕ → S) → ℝ := fun s ω => G s (fun v => ω i v) (shiftStack s i ω)
    with hfdef
  have hGm : ∀ s p, Measurable (G s p) := by
    intro s p
    simp only [hGdef]
    split_ifs
    · exact (measurable_pathV _ r a).const_mul _
    · exact measurable_const
  have hGb : ∀ s p ω', |G s p ω'| ≤ a ^ s * B := by
    intro s p ω'
    simp only [hGdef]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (pow_nonneg ha0.le s)]
      exact mul_le_mul_of_nonneg_left (hpb _ _) (pow_nonneg ha0.le s)
    · simp only [abs_zero]; positivity
  have hfm : ∀ s, Measurable (f s) := by
    intro s
    have hG2 : Measurable (fun q : (Fin (s + 1) → S) × (Fin k → ℕ → S) => G s q.1 q.2) :=
      measurable_from_prod_countable_right fun p => hGm s p
    exact hG2.comp (((D_measurable_restr s).comp (measurable_pi_apply i)).prodMk
      (D_measurable_shiftStack s i))
  have hcond : ∀ (s : ℕ) (w : ℕ → S), τ (D_ext (fun v : Fin (s + 1) => w v)) = s ↔ τ w = s :=
    fun s w => D_stop_eq_iff hτ.1 s (fun v hv => D_ext_restr w v hv)
  have hf2eq : ∀ ω, f2 ω = ∑' s, f s ω := by
    intro ω
    simp only [hf2def, hfdef, hGdef, hcond, D_contRule_ext]
    obtain h | ⟨n, h⟩ := (em (τ (ω i) = ⊤)).imp id ENat.ne_top_iff_exists.1
    · simp only [h]
      rw [show discountPow a ⊤ = 0 from rfl]
      simp
    · rw [← h, tsum_eq_single n (fun s hs => by simp [Ne.symm hs])]
      simp [discountPow]
  have hf2m : Measurable f2 := by
    rw [show f2 = fun ω => ∑' s, f s ω from funext hf2eq]
    exact Measurable.tsum hfm
  have hf2b : ∀ ω, |f2 ω| ≤ B := by
    intro ω
    simp only [hf2def, abs_mul]
    obtain ⟨h0, h1⟩ := D_discountPow_bounds ha0 ha1 (τ (ω i))
    rw [abs_of_nonneg h0]
    calc discountPow a (τ (ω i)) * _ ≤ 1 * B :=
          mul_le_mul h1 (hpb _ _) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have hdssm : Measurable (discountedStoppedSum a r τ) := D_measurable_dss hM ha0.le ha1 hτm
  have hI1 : Integrable (fun ω : Fin k → ℕ → S => discountedStoppedSum a r τ (ω i)) (stack P x) :=
    Integrable.of_bound (hdssm.comp (measurable_pi_apply i)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact D_abs_dss_le hM ha0.le ha1 τ (ω i))
  have hI2 : Integrable f2 (stack P x) :=
    Integrable.of_bound hf2m.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf2b ω)
  rw [hV0, integral_congr_ae hsplit, integral_add hI1 hI2]
  congr 1
  · unfold stoppedReward
    rw [← (measurePreserving_eval (fun j => markovChainMeasure P (x j)) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable hdssm.aestronglyMeasurable]
    rfl
  · set gs : ℕ → (ℕ → S) → ℝ := fun s w => if τ w = s then a ^ s *
        markovBanditDiscountedValue P r a (detPolicy (ruleSel (contRule ρ x i s w)))
          (Function.update x i (w s)) else 0 with hgsdef
    have hgsm : ∀ s, Measurable (gs s) := by
      intro s
      refine D_meas_of_dep s (gs s) fun w => ?_
      simp only [hgsdef, hcond, D_contRule_ext, D_ext_restr w s le_rfl]
    have hgsb : ∀ s w, |gs s w| ≤ a ^ s * B := by
      intro s w
      simp only [hgsdef]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (pow_nonneg ha0.le s)]
        exact mul_le_mul_of_nonneg_left (hVb _ _) (pow_nonneg ha0.le s)
      · simp only [abs_zero]; positivity
    have hfs : ∀ s, ∫ ω, f s ω ∂stack P x = ∫ w, gs s w ∂markovChainMeasure P (x i) := by
      intro s
      have hGb' : ∀ p ω', |G s p ω'| ≤ B := fun p ω' => (hGb s p ω').trans (by
        calc a ^ s * B ≤ 1 * B :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ ha0.le ha1.le) hBnn
          _ = B := one_mul B)
      rw [show (∫ ω, f s ω ∂stack P x) =
          ∫ ω, G s (fun v => ω i v) (shiftStack s i ω) ∂stack P x from rfl,
        stack_markov P x i s (G s) (hGm s) B hGb']
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hGdef, hgsdef, hcond, D_contRule_ext, D_ext_restr w s le_rfl]
      by_cases hw : τ w = s
      · simp only [hw, if_true]
        rw [integral_const_mul, hdetV]
      · simp only [hw, if_false, integral_zero]
    have hBf : ∀ s ω, |f s ω| ≤ a ^ s * B := fun s ω => hGb s _ _
    rw [integral_congr_ae (ae_of_all _ hf2eq), D_integral_tsum ha0.le ha1 hfm hBnn hBf]
    simp_rw [hfs]
    rw [← D_integral_tsum ha0.le ha1 hgsm hBnn hgsb]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hgsdef, hgdef, hπ'def]
    obtain h | ⟨n, h⟩ := (em (τ w = ⊤)).imp id ENat.ne_top_iff_exists.1
    · simp only [h]
      rw [show discountPow a ⊤ = 0 from rfl]
      simp
    · rw [← h, tsum_eq_single n (fun s hs => by simp [Ne.symm hs])]
      simp [discountPow]

end FSReg

open MeasureTheory ProbabilityTheory BanditAlgorithm AllocationIndices AllocationIndices.Freezing

theorem solution {T : Type*} [MeasurableSpace T] [Countable T]
    [MeasurableSingletonClass T] (P : Kernel T T) [IsMarkovKernel P] {r : T → ℝ}
    (hr : BoundedReward r) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {ε : ℝ} {k : ℕ}
    (ρ : StageRule k T) (hρ : ρ.IsEpsIndexStar P r a ε) (π : MarkovBanditPolicy k T)
    (hπ : ∀ (n : ℕ) (h : MarkovBanditHistory k T n), (π.select n) h {ρ.prescribedArm h} = 1)
    (x : Fin k → T) :
    ∃ π' : (ℕ → T) → MarkovBanditPolicy k T,
      (∀ ω, IsEpsIndexStarPolicy P r a ε (π' ω)) ∧
      Integrable (fun ω ↦ discountPow a (ρ.stop 0 (fun _ ↦ x) ω) *
          markovBanditDiscountedValue P r a (π' ω)
            (Function.update x (ρ.arm 0 (fun _ ↦ x)) (ω (ρ.stop 0 (fun _ ↦ x) ω).toNat)))
        (markovChainMeasure P (x (ρ.arm 0 (fun _ ↦ x)))) ∧
      markovBanditDiscountedValue P r a π x =
        stoppedReward P r a (ρ.stop 0 (fun _ ↦ x)) (x (ρ.arm 0 (fun _ ↦ x))) +
          ∫ ω, discountPow a (ρ.stop 0 (fun _ ↦ x) ω) *
              markovBanditDiscountedValue P r a (π' ω)
                (Function.update x (ρ.arm 0 (fun _ ↦ x)) (ω (ρ.stop 0 (fun _ ↦ x) ω).toNat))
            ∂markovChainMeasure P (x (ρ.arm 0 (fun _ ↦ x))) :=
  FSReg.D_first_stage P hr ha0 ha1 ρ hρ π hπ x
