-- Prove2me | solution 1 for MindUploadingTheory.memory_kernel_perturbation_bound
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T06:51:39.211669+00:00
-- url     : https://prove2.me/submissions/7d7649a2-e6de-4b7c-bab7-a29dcd3da563

import Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open scoped BigOperators
open MindUploadingTheory

namespace P2MMem

lemma exp_int {L x : ℝ} : ∫ s in (0:ℝ)..x, L * Real.exp (L * s) = Real.exp (L * x) - 1 := by
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) x, HasDerivAt (fun s : ℝ => Real.exp (L * s))
      (L * Real.exp (L * s)) s := by
    intro s _
    have h0 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id' s
    have h1 : HasDerivAt (fun s : ℝ => L * s) (L * 1) s := HasDerivAt.const_mul L h0
    have h2 := HasDerivAt.exp h1
    have e : Real.exp (L * s) * (L * 1) = L * Real.exp (L * s) := by ring
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => L * s))).intervalIntegrable _ _)]
  simp

lemma super {e0 ε c L x : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hx : 0 ≤ x) (he0 : 0 ≤ e0) (hε : 0 ≤ ε) :
    ∫ s in (0:ℝ)..x, (L * ((e0 + ε + c * s) * Real.exp (L * s)) + c)
      ≤ (e0 + ε + c * x) * Real.exp (L * x) - e0 - ε := by
  have hmono : ∫ s in (0:ℝ)..x, (L * ((e0 + ε + c * s) * Real.exp (L * s)) + c)
      ≤ ∫ s in (0:ℝ)..x, ((e0 + ε + c * x) * (L * Real.exp (L * s)) + c) := by
    apply intervalIntegral.integral_mono_on hx
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro s hs
      have h1 : e0 + ε + c * s ≤ e0 + ε + c * x := by nlinarith [hs.2]
      have h2 : 0 ≤ L * Real.exp (L * s) := mul_nonneg hL (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, exp_int]
  · simp
    ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop


lemma gronwall_eps (e : ℝ → ℝ) (he : Continuous e) (T L c e0 ε : ℝ) (hT : 0 ≤ T)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (he0n : 0 ≤ e0) (hε : 0 < ε) (he0 : e 0 ≤ e0)
    (hstep : ∀ t ∈ Set.Icc 0 T, ∀ g : ℝ → ℝ, Continuous g → (∀ s ∈ Set.Icc 0 t, 0 ≤ g s) →
        (∀ s ∈ Set.Icc 0 t, ∀ v ∈ Set.Icc 0 s, e v ≤ g s) →
        e t ≤ e0 + ∫ s in (0:ℝ)..t, (L * g s + c)) :
    ∀ t ∈ Set.Icc 0 T, e t ≤ (e0 + ε + c * t) * Real.exp (L * t) := by
  set g : ℝ → ℝ := fun t => (e0 + ε + c * t) * Real.exp (L * t) with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hgnn : ∀ s, 0 ≤ s → 0 ≤ g s := fun s hs =>
    mul_nonneg (by nlinarith) (Real.exp_pos _).le
  have hgmono : ∀ v s, 0 ≤ v → v ≤ s → g v ≤ g s := by
    intro v s hv hvs
    simp only [hg]
    have h1 : e0 + ε + c * v ≤ e0 + ε + c * s := by nlinarith
    have h2 : Real.exp (L * v) ≤ Real.exp (L * s) := Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith)
  by_contra hcon
  push_neg at hcon
  obtain ⟨t1, ht1, ht1b⟩ := hcon
  set Bad : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ g t < e t} with hBad
  have hne : Bad.Nonempty := ⟨t1, ht1, ht1b⟩
  have hbdd : BddBelow Bad := ⟨0, fun t ht => ht.1.1⟩
  set ts := sInf Bad with hts
  have hts0 : 0 ≤ ts := le_csInf hne (fun t ht => ht.1.1)
  have htsT : ts ≤ T := (csInf_le hbdd (show t1 ∈ Bad from ⟨ht1, ht1b⟩)).trans ht1.2
  have hbefore : ∀ r ∈ Set.Icc 0 T, r < ts → e r ≤ g r := by
    intro r hr hrt
    by_contra h
    push_neg at h
    have := csInf_le hbdd (show r ∈ Bad from ⟨hr, h⟩)
    linarith
  have hg0 : g 0 = e0 + ε := by simp [hg]
  have hat : e ts ≤ g ts := by
    by_contra h
    push_neg at h
    rcases hts0.eq_or_lt with h0 | hpos
    · rw [← h0] at h
      rw [hg0] at h
      linarith
    · have hopen : IsOpen {t | g t < e t} := isOpen_lt hgc he
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen ts h
      set m := min δ ts with hm
      have hmpos : 0 < m := lt_min hδ hpos
      have hr : ts - m / 2 ∈ Metric.ball ts δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have : m ≤ δ := min_le_left _ _
        rw [abs_of_neg (by linarith)]
        linarith
      have hmem := hball hr
      have hr0 : 0 ≤ ts - m / 2 := by
        have : m ≤ ts := min_le_right _ _
        linarith
      have := hbefore (ts - m / 2) ⟨hr0, by linarith⟩ (by linarith)
      have h2 : g (ts - m / 2) < e (ts - m / 2) := hmem
      linarith
  have hle : ∀ r ∈ Set.Icc 0 ts, e r ≤ g r := by
    intro r hr
    rcases hr.2.eq_or_lt with h | h
    · rw [h]; exact hat
    · exact hbefore r ⟨hr.1, hr.2.trans htsT⟩ h
  have hstrict : e ts < g ts := by
    have h1 := hstep ts ⟨hts0, htsT⟩ g hgc (fun s hs => hgnn s hs.1)
      (fun s hs v hv => (hle v ⟨hv.1, hv.2.trans hs.2⟩).trans (hgmono v s hv.1 hv.2))
    have h2 := super (e0 := e0) (ε := ε) (c := c) (L := L) (x := ts) hL hc hts0 he0n hε.le
    have : ∫ s in (0:ℝ)..ts, (L * g s + c) =
        ∫ s in (0:ℝ)..ts, (L * ((e0 + ε + c * s) * Real.exp (L * s)) + c) := rfl
    rw [this] at h1
    have h3 : g ts = (e0 + ε + c * ts) * Real.exp (L * ts) := rfl
    linarith
  have hopen2 : IsOpen {t | e t < g t} := isOpen_lt he hgc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen2 ts hstrict
  have hfin : ts + δ ≤ ts := by
    apply le_csInf hne
    intro t ht
    by_contra h
    push_neg at h
    have hts_le : ts ≤ t := csInf_le hbdd ht
    have : t ∈ Metric.ball ts δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have := hball this
    have h2 : e t < g t := this
    have h3 : g t < e t := ht.2
    linarith
  linarith

lemma gronwall_core (e : ℝ → ℝ) (he : Continuous e) (T L c e0 : ℝ) (hT : 0 ≤ T)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (he0n : 0 ≤ e0) (he0 : e 0 ≤ e0)
    (hstep : ∀ t ∈ Set.Icc 0 T, ∀ g : ℝ → ℝ, Continuous g → (∀ s ∈ Set.Icc 0 t, 0 ≤ g s) →
        (∀ s ∈ Set.Icc 0 t, ∀ v ∈ Set.Icc 0 s, e v ≤ g s) →
        e t ≤ e0 + ∫ s in (0:ℝ)..t, (L * g s + c)) :
    ∀ t ∈ Set.Icc 0 T, e t ≤ (e0 + c * t) * Real.exp (L * t) := by
  intro t ht
  apply le_of_forall_pos_le_add
  intro η hη
  have hE := Real.exp_pos (L * t)
  have h := gronwall_eps e he T L c e0 (η / Real.exp (L * t)) hT hL hc he0n (div_pos hη hE) he0 hstep t ht
  have : (e0 + η / Real.exp (L * t) + c * t) * Real.exp (L * t)
      = (e0 + c * t) * Real.exp (L * t) + η := by
    have h1 : η / Real.exp (L * t) * Real.exp (L * t) = η := div_mul_cancel₀ η hE.ne'
    nlinarith [h1]
  linarith


lemma conv_cont {K u : ℝ → ℝ} (hK : Continuous K) (hu : Continuous u) :
    Continuous (fun s : ℝ => ∫ v in (0:ℝ)..s, K (s - v) * u v) := by
  have hf : Continuous (Function.uncurry fun (x v : ℝ) => K (x - v) * u v) := by
    have : (Function.uncurry fun (x v : ℝ) => K (x - v) * u v)
        = fun p : ℝ × ℝ => K (p.1 - p.2) * u p.2 := by
      ext p; rfl
    rw [this]
    exact (hK.comp (continuous_fst.sub continuous_snd)).mul (hu.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
    (μ := MeasureTheory.volume) (f := fun (x v : ℝ) => K (x - v) * u v) hf continuous_id

lemma int_abs_mono {K : ℝ → ℝ} (hK : Continuous K) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∫ w in (0:ℝ)..s, |K w| ≤ ∫ w in (0:ℝ)..T, |K w| := by
  apply intervalIntegral.integral_mono_interval le_rfl hs hsT
  · exact Filter.Eventually.of_forall (fun w => abs_nonneg _)
  · exact (hK.abs).intervalIntegrable _ _

lemma conv_abs_le {K u : ℝ → ℝ} (hK : Continuous K) (hu : Continuous u) {s β B : ℝ}
    (hs : 0 ≤ s) (hβ : ∀ v ∈ Set.Icc (0:ℝ) s, |u v| ≤ β) (hB : ∫ w in (0:ℝ)..s, |K w| ≤ B) :
    |∫ v in (0:ℝ)..s, K (s - v) * u v| ≤ B * β := by
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0 ⟨le_rfl, hs⟩)
  calc |∫ v in (0:ℝ)..s, K (s - v) * u v|
      ≤ ∫ v in (0:ℝ)..s, |K (s - v) * u v| := intervalIntegral.abs_integral_le_integral_abs hs
    _ ≤ ∫ v in (0:ℝ)..s, |K (s - v)| * β := by
        apply intervalIntegral.integral_mono_on hs
        · apply Continuous.intervalIntegrable
          exact ((hK.comp (continuous_const.sub continuous_id)).mul hu).abs
        · apply Continuous.intervalIntegrable
          exact ((hK.comp (continuous_const.sub continuous_id)).abs).mul continuous_const
        · intro v hv
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hβ v hv) (abs_nonneg _)
    _ = (∫ v in (0:ℝ)..s, |K (s - v)|) * β := by
        rw [intervalIntegral.integral_mul_const]
    _ = (∫ w in (0:ℝ)..s, |K w|) * β := by
        have := intervalIntegral.integral_comp_sub_left (a := 0) (b := s) (fun w => |K w|) s
        simp only [sub_self, sub_zero] at this
        rw [this]
    _ ≤ B * β := mul_le_mul_of_nonneg_right hB hβ0


lemma step_bound
    (F G K Kh eta etah z zh : ℝ → ℝ)
    (T LF LG B M delta r : ℝ)
    (hLF : 0 ≤ LF) (hLG : 0 ≤ LG)
    (hG : Continuous G) (hK : Continuous K) (hKh : Continuous Kh)
    (hz : Continuous z) (hzh : Continuous zh)
    (hFl : ∀ x y, |F x - F y| ≤ LF * |x-y|)
    (hGl : ∀ x y, |G x - G y| ≤ LG * |x-y|)
    (hKb : ∫ s in (0:ℝ)..T, |K s| ≤ B) (hKd : ∫ s in (0:ℝ)..T, |K s - Kh s| ≤ delta)
    (hGb : ∀ t ∈ Set.Icc 0 T, |G (zh t)| ≤ M)
    (her : ∀ t ∈ Set.Icc 0 T, |eta t - etah t| ≤ r)
    (s : ℝ) (hs : s ∈ Set.Icc 0 T) (β : ℝ)
    (hβ : ∀ v ∈ Set.Icc (0:ℝ) s, |z v - zh v| ≤ β) :
    |(F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s) -
      (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s)| ≤
      (LF + LG * B) * β + (M * delta + r) := by
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hint1 : IntervalIntegrable (fun v => K (s - v) * G (z v)) MeasureTheory.volume 0 s :=
    ((hK.comp (continuous_const.sub continuous_id)).mul (hG.comp hz)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun v => Kh (s - v) * G (zh v)) MeasureTheory.volume 0 s :=
    ((hKh.comp (continuous_const.sub continuous_id)).mul (hG.comp hzh)).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun v => K (s - v) * (G (z v) - G (zh v)))
      MeasureTheory.volume 0 s :=
    ((hK.comp (continuous_const.sub continuous_id)).mul
      ((hG.comp hz).sub (hG.comp hzh))).intervalIntegrable _ _
  have hint4 : IntervalIntegrable (fun v => (K (s - v) - Kh (s - v)) * G (zh v))
      MeasureTheory.volume 0 s :=
    (((hK.comp (continuous_const.sub continuous_id)).sub
      (hKh.comp (continuous_const.sub continuous_id))).mul (hG.comp hzh)).intervalIntegrable _ _
  have hdec : memoryConvolution K (fun v => G (z v)) s - memoryConvolution Kh (fun v => G (zh v)) s
      = (∫ v in (0:ℝ)..s, K (s - v) * (G (z v) - G (zh v))) +
        ∫ v in (0:ℝ)..s, (K (s - v) - Kh (s - v)) * G (zh v) := by
    unfold memoryConvolution
    rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_add hint3 hint4]
    apply intervalIntegral.integral_congr
    intro v _
    simp only
    ring
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0 ⟨le_rfl, hs0⟩)
  have b1 : |F (z s) - F (zh s)| ≤ LF * β :=
    (hFl _ _).trans (mul_le_mul_of_nonneg_left (hβ s ⟨hs0, le_rfl⟩) hLF)
  have b2 : |∫ v in (0:ℝ)..s, K (s - v) * (G (z v) - G (zh v))| ≤ B * (LG * β) := by
    apply conv_abs_le (K := K) (u := fun v => G (z v) - G (zh v)) hK
      ((hG.comp hz).sub (hG.comp hzh)) hs0
    · intro v hv
      exact (hGl _ _).trans (mul_le_mul_of_nonneg_left (hβ v hv) hLG)
    · exact (int_abs_mono hK hs0 hsT).trans hKb
  have b3 : |∫ v in (0:ℝ)..s, (K (s - v) - Kh (s - v)) * G (zh v)| ≤ delta * M := by
    apply conv_abs_le (K := fun w => K w - Kh w) (u := fun v => G (zh v)) (hK.sub hKh)
      (hG.comp hzh) hs0
    · intro v hv
      exact hGb v ⟨hv.1, hv.2.trans hsT⟩
    · exact (int_abs_mono (hK.sub hKh) hs0 hsT).trans hKd
  have b4 := her s hs
  have heq : (F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s) -
      (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s) =
      (F (z s) - F (zh s)) +
      ((∫ v in (0:ℝ)..s, K (s - v) * (G (z v) - G (zh v))) +
        ∫ v in (0:ℝ)..s, (K (s - v) - Kh (s - v)) * G (zh v)) + (eta s - etah s) := by
    rw [← hdec]; ring
  rw [heq]
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

end P2MMem

theorem solution
    (F G K Kh eta etah z zh : ℝ → ℝ)
    (T LF LG B M delta r e0 : ℝ)
    (hT : 0 ≤ T) (hLF : 0 ≤ LF) (hLG : 0 ≤ LG) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hd : 0 ≤ delta) (hr : 0 ≤ r) (he0 : 0 ≤ e0)
    (hF : Continuous F) (hG : Continuous G)
    (hK : Continuous K) (hKh : Continuous Kh)
    (heta : Continuous eta) (hetah : Continuous etah)
    (hz : Continuous z) (hzh : Continuous zh)
    (hFl : ∀ x y, |F x - F y| ≤ LF * |x-y|)
    (hGl : ∀ x y, |G x - G y| ≤ LG * |x-y|)
    (hKb : ∫ s in (0:ℝ)..T, |K s| ≤ B)
    (hKd : ∫ s in (0:ℝ)..T, |K s - Kh s| ≤ delta)
    (hGb : ∀ t ∈ Set.Icc 0 T, |G (zh t)| ≤ M)
    (her : ∀ t ∈ Set.Icc 0 T, |eta t - etah t| ≤ r)
    (hinit : |z 0 - zh 0| ≤ e0)
    (hzEq : ∀ t ∈ Set.Icc 0 T,
      z t = z 0 + ∫ s in (0:ℝ)..t,
        (F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s))
    (hzhEq : ∀ t ∈ Set.Icc 0 T,
      zh t = zh 0 + ∫ s in (0:ℝ)..t,
        (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s)) :
    ∀ t ∈ Set.Icc 0 T,
      |z t - zh t| ≤ (e0 + (M*delta+r)*t) * Real.exp ((LF+LG*B)*t) := by
  have hcA : Continuous (fun s => F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s) :=
    ((hF.comp hz).add (P2MMem.conv_cont hK (hG.comp hz))).add heta
  have hcAh : Continuous
      (fun s => F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s) :=
    ((hF.comp hzh).add (P2MMem.conv_cont hKh (hG.comp hzh))).add hetah
  have hid : ∀ t ∈ Set.Icc (0:ℝ) T, z t - zh t = (z 0 - zh 0) + ∫ s in (0:ℝ)..t,
      ((F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s) -
       (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s)) := by
    intro t ht
    rw [intervalIntegral.integral_sub (hcA.intervalIntegrable _ _) (hcAh.intervalIntegrable _ _)]
    have h1 := hzEq t ht
    have h2 := hzhEq t ht
    linarith
  have hL : 0 ≤ LF + LG * B := by positivity
  have hc : 0 ≤ M * delta + r := by positivity
  apply P2MMem.gronwall_core (fun t => |z t - zh t|) (continuous_abs.comp (hz.sub hzh)) T
    (LF + LG * B) (M * delta + r) e0 hT hL hc he0 hinit
  intro t ht g hgc hg0 hgs
  have ht0 : 0 ≤ t := ht.1
  show |z t - zh t| ≤ e0 + ∫ s in (0:ℝ)..t, ((LF + LG * B) * g s + (M * delta + r))
  rw [hid t ht]
  calc |(z 0 - zh 0) + ∫ s in (0:ℝ)..t,
        ((F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s) -
         (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s))|
      ≤ |z 0 - zh 0| + |∫ s in (0:ℝ)..t,
        ((F (z s) + memoryConvolution K (fun v => G (z v)) s + eta s) -
         (F (zh s) + memoryConvolution Kh (fun v => G (zh v)) s + etah s))| := abs_add_le _ _
    _ ≤ e0 + ∫ s in (0:ℝ)..t, ((LF + LG * B) * g s + (M * delta + r)) := by
        refine add_le_add hinit ?_
        refine (intervalIntegral.abs_integral_le_integral_abs ht0).trans ?_
        apply intervalIntegral.integral_mono_on ht0
        · apply Continuous.intervalIntegrable
          exact (hcA.sub hcAh).abs
        · apply Continuous.intervalIntegrable
          exact (continuous_const.mul hgc).add continuous_const
        · intro s hs
          exact P2MMem.step_bound F G K Kh eta etah z zh T LF LG B M delta r hLF hLG hG hK hKh hz hzh
            hFl hGl hKb hKd hGb her s ⟨hs.1, hs.2.trans ht.2⟩ (g s) (hgs s hs)

