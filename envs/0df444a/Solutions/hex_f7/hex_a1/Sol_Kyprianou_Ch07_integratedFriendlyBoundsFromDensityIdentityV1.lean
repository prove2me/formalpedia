-- Prove2me | solution 1 for Kyprianou.Ch07.integratedFriendlyBoundsFromDensityIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T17:06:53.210485+00:00
-- url     : https://prove2.me/submissions/ef2999ce-fae2-40f2-99e2-48a612a7df75

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- An almost-everywhere comparison extends to all positive points when
    the left function has its right limit and the right function decreases. -/
private theorem aeRightComparison (f g : ℝ → ENNReal)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hf : AntitoneOn f (Ioi 0)) (hg : AntitoneOn g (Ioi 0))
    (hlim : ∀ x : ℝ, 0 < x → (⨆ n, f (x+a n)) = f x)
    (hAE : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → f x ≤ g x) :
    ∀ x : ℝ, 0 < x → f x ≤ g x := by
  intro x hx
  rw [← hlim x hx]
  apply iSup_le
  intro n
  let S := Ioo x (x+a n)
  have hS : (volume : Measure ℝ).restrict S ≠ 0 := by
    intro hz
    have hh := congrArg (fun m : Measure ℝ => m univ) hz
    have hp : 0 < volume S := by
      rw [show S = Ioo x (x+a n) from rfl,Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith [ha n])
    exact hp.ne' (by simpa using hh)
  letI : (ae ((volume : Measure ℝ).restrict S)).NeBot := ae_neBot.mpr hS
  have hev : ∀ᵐ y ∂(volume : Measure ℝ).restrict S, y ∈ S ∧ (0 < y → f y ≤ g y) :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioo).and (ae_restrict_of_ae hAE)
  obtain ⟨y,hy,hyg⟩ := hev.exists
  have hy' : x < y ∧ y < x+a n := hy
  have hy0 : 0 < y := hx.trans hy'.1
  have hxa : 0 < x+a n := by linarith [ha n]
  exact (hf hy0 hxa hy'.2.le).trans ((hyg hy0).trans (hg hx hy0 hy'.1.le))

/-- Recover both positive and negative integrated friendly inequalities
    from the almost-everywhere density convolution identity. -/
theorem solution (ν μ A B : Measure ℝ) (e : NNReal)
    (hAE : ∀ᵐ x ∂(volume : Measure ℝ),
      (if 0 < x then ∫⁻ z, ENNReal.ofReal (z-x) ∂A else 0) +
        (if 0 < -x then ∫⁻ z, ENNReal.ofReal (z+x) ∂B else 0) =
      (e:ENNReal)*(if 0 < x then ν (Ioi x) else 0) +
        lconvolution
          (fun x => if 0 < x then ν (Ioi x) else 0)
          (fun x => if 0 < -x then μ (Ioi (-x)) else 0) volume x) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
        (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
      (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
        (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by
  classical
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hAnti : Antitone a := fun n m hnm =>
    div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add (Nat.cast_le.mpr hnm) le_rfl)
  have ha0 : Tendsto a atTop (𝓝 0) := by simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F (x : ℝ) := if 0 < x then ν (Ioi x) else 0
  let G (x : ℝ) := if 0 < x then μ (Ioi x) else 0
  let N (x : ℝ) := G (-x)
  let T (M : Measure ℝ) (x : ℝ) := ∫⁻ z, ENNReal.ofReal (z-x) ∂M
  let P (x : ℝ) := ∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume
  let Q (x : ℝ) := ∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume
  have hTail (M : Measure ℝ) : Antitone (fun x : ℝ => M (Ioi x)) :=
    fun x y hxy => measure_mono (Ioi_subset_Ioi hxy)
  have hF : Measurable F :=
    Measurable.ite measurableSet_Ioi (hTail ν).measurable measurable_const
  have hG : Measurable G :=
    Measurable.ite measurableSet_Ioi (hTail μ).measurable measurable_const
  have hN : Measurable N := hG.comp measurable_neg
  have hPres : MeasurePreserving (fun u : ℝ => -u) volume volume :=
    Measure.measurePreserving_neg volume
  have hP (x : ℝ) (hx : 0 < x) : lconvolution F N volume x = P x := by
    rw [lconvolution_comm]
    rw [lconvolution_def]
    have he : (fun y : ℝ => N y * F (-y+x)) = fun y => N y * F (x-y) := by
      funext y
      rw [show -y+x = x-y by ring]
    rw [he]
    have hm : Measurable (fun y : ℝ => N y * F (x-y)) :=
      hN.mul (hF.comp (measurable_const.sub measurable_id))
    dsimp only [P]
    rw [← hPres.lintegral_comp hm,← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro u
    by_cases hu : 0 < u
    · have hxu : 0 < x+u := add_pos hx hu
      simp [F,G,N,hu,hxu,show u ∈ Ioi (0:ℝ) from hu,mul_comm]
    · simp [F,G,N,hu,show u ∉ Ioi (0:ℝ) from hu]
  have hQ (x : ℝ) (hx : 0 < x) : lconvolution F N volume (-x) = Q x := by
    rw [lconvolution_def]
    have he : (fun y : ℝ => F y * N (-y + -x)) = fun y => F y * N (-x-y) := by
      funext y
      rw [show -y + -x = -x-y by ring]
    rw [he]
    dsimp only [Q]
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro u
    by_cases hu : 0 < u
    · have hxu : 0 < x+u := add_pos hx hu
      simp [F,G,N,hu,show u ∈ Ioi (0:ℝ) from hu,neg_sub,show -x < u by linarith,add_comm u x]
    · simp [F,G,N,hu,show u ∉ Ioi (0:ℝ) from hu]
  have hAE' : ∀ᵐ x ∂(volume : Measure ℝ),
      (if 0 < x then T A x else 0) + (if 0 < -x then T B (-x) else 0) =
        (e:ENNReal)*F x + lconvolution F N volume x := by
    filter_upwards [hAE] with x hx
    simpa only [F,N,G,T,sub_neg_eq_add] using hx
  have hPa : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → P x ≤ T A x := by
    filter_upwards [hAE'] with x h hx
    rw [if_pos hx,if_neg (by linarith : ¬ 0 < -x),add_zero,hP x hx] at h
    exact h ▸ le_add_self
  have hRefl := hPres.quasiMeasurePreserving.ae hAE'
  have hQa : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → T B x = Q x := by
    filter_upwards [hRefl] with x h hx
    change (if 0 < -x then T A (-x) else 0) +
      (if 0 < -(-x) then T B (-(-x)) else 0) =
      (e:ENNReal)*F (-x) + lconvolution F N volume (-x) at h
    have hn : ¬ 0 < -x := by linarith
    rw [if_neg hn,neg_neg,if_pos hx,zero_add,hQ x hx] at h
    simpa only [F,if_neg hn,mul_zero,zero_add] using h
  have hTanti (M : Measure ℝ) : Antitone (T M) := by
    intro x y hxy
    exact lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (by linarith))
  have hPanti : Antitone P := by
    intro x y hxy
    exact lintegral_mono (fun u => mul_le_mul' (hTail ν (by linarith)) le_rfl)
  have hQanti : Antitone Q := by
    intro x y hxy
    exact lintegral_mono (fun u => mul_le_mul' le_rfl (hTail μ (by linarith)))
  have hTailSup (M : Measure ℝ) (x : ℝ) : (⨆ n, M (Ioi (x+a n))) = M (Ioi x) := by
    have hs : Monotone (fun n => Ioi (x+a n)) :=
      fun n m hnm => Ioi_subset_Ioi (by linarith [hAnti hnm])
    have he : (⋃ n, Ioi (x+a n)) = Ioi x := by
      ext z
      simp only [mem_iUnion,mem_Ioi]
      constructor
      · rintro ⟨n,hn⟩
        linarith [ha n]
      · intro hz
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨n,by linarith [show a n < z-x from hn]⟩
    rw [← hs.measure_iUnion,he]
  have hPSup (x : ℝ) : (⨆ n, P (x+a n)) = P x := by
    dsimp only [P]
    rw [← lintegral_iSup (f := fun n u => ν (Ioi (x+a n+u))*μ (Ioi u)) (fun n => ((hTail ν).measurable.comp (measurable_const.add measurable_id)).mul (hTail μ).measurable)
      (fun n m hnm u => mul_le_mul' (hTail ν (by linarith [hAnti hnm])) le_rfl)]
    apply lintegral_congr
    intro u
    rw [← ENNReal.iSup_mul]
    simpa only [add_right_comm x u] using congrArg (fun z => z * μ (Ioi u)) (hTailSup ν (x+u))
  have hQSup (x : ℝ) : (⨆ n, Q (x+a n)) = Q x := by
    dsimp only [Q]
    rw [← lintegral_iSup (f := fun n u => ν (Ioi u)*μ (Ioi (x+a n+u))) (fun n => (hTail ν).measurable.mul ((hTail μ).measurable.comp (measurable_const.add measurable_id)))
      (fun n m hnm u => mul_le_mul' le_rfl (hTail μ (by linarith [hAnti hnm])))]
    apply lintegral_congr
    intro u
    rw [← ENNReal.mul_iSup]
    simpa only [add_right_comm x u] using congrArg (fun z => ν (Ioi u) * z) (hTailSup μ (x+u))
  have hTSup (M : Measure ℝ) (x : ℝ) : (⨆ n, T M (x+a n)) = T M x := by
    rw [← lintegral_iSup (fun n => (show Measurable fun z : ℝ => ENNReal.ofReal (z-(x+a n)) by fun_prop))
      (fun n m hnm z => ENNReal.ofReal_le_ofReal (by linarith [hAnti hnm]))]
    apply lintegral_congr
    intro z
    have hm : Monotone (fun n => ENNReal.ofReal (z-(x+a n))) :=
      fun n m hnm => ENNReal.ofReal_le_ofReal (by linarith [hAnti hnm])
    have hlim : Tendsto (fun n => ENNReal.ofReal (z-(x+a n))) atTop (𝓝 (ENNReal.ofReal (z-x))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      simpa using (tendsto_const_nhds (x:=z)).sub ((tendsto_const_nhds (x:=x)).add ha0)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hm) hlim
  intro x hx
  refine ⟨aeRightComparison P (T A) a ha (hPanti.antitoneOn (Ioi 0)) ((hTanti A).antitoneOn (Ioi 0)) (fun y _ => hPSup y) hPa x hx,?_⟩
  apply le_antisymm
  · exact aeRightComparison (T B) Q a ha ((hTanti B).antitoneOn (Ioi 0)) (hQanti.antitoneOn (Ioi 0)) (fun y _ => hTSup B y) (hQa.mono (fun y h hy => (h hy).le)) x hx
  · exact aeRightComparison Q (T B) a ha (hQanti.antitoneOn (Ioi 0)) ((hTanti B).antitoneOn (Ioi 0)) (fun y _ => hQSup y) (hQa.mono (fun y h hy => (h hy).ge)) x hx
