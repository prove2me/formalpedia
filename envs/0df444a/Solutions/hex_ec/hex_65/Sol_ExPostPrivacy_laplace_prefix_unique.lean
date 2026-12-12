-- Prove2me | solution 1 for ExPostPrivacy.laplace_prefix_unique
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:15:46.158086+00:00
-- url     : https://prove2.me/submissions/c4235004-a8d5-4d13-8059-9b97074641a5

import Definitions.hex_43.hex_52.Def_ExPostPrivacy_Terminal

open MeasureTheory ProbabilityTheory ExPostPrivacy Finset
open scoped ENNReal NNReal

private theorem lap_nonzero (t : ℝ) (ht : 0 < t) (L : StrongDual ℝ ℝ) :
    charFunDual (PrivLearn.Generic.laplace t) L ≠ 0 := by
  let a := (t : ℂ)⁻¹ + (L 1 : ℂ) * Complex.I
  let b := -(t : ℂ)⁻¹ + (L 1 : ℂ) * Complex.I
  have ha : 0 < a.re := by simp [a,← Complex.ofReal_inv,ht]
  have hb : b.re < 0 := by simp [b,← Complex.ofReal_inv,ht]
  have hl (x : ℝ) : L x = x * L 1 := by
    simpa using L.map_smul x (1 : ℝ)
  let f := fun x : ℝ => Complex.exp ((-((|x| : ℝ) : ℂ) / (t : ℂ)) + (L x : ℂ)*Complex.I)
  have e₁ : Set.EqOn (fun x : ℝ => Complex.exp (a*x)) f (Set.Iic (0 : ℝ)) := by
    intro x hx
    dsimp only [f,a]
    rw [hl x,abs_of_nonpos (Set.mem_Iic.mp hx),Complex.ofReal_neg,Complex.ofReal_mul]
    congr 1
    ring
  have e₂ : Set.EqOn (fun x : ℝ => Complex.exp (b*x)) f (Set.Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only [f,b]
    rw [hl x,abs_of_pos (Set.mem_Ioi.mp hx),Complex.ofReal_mul]
    congr 1
    ring
  have hf : Integrable f := by
    have h₁ := (integrableOn_exp_mul_complex_Iic ha 0).congr_fun e₁ measurableSet_Iic
    have h₂ := (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun e₂ measurableSet_Ioi
    simpa using h₁.union h₂
  have hne : (∫ x, f x) ≠ 0 := by
    rw [← integral_add_compl measurableSet_Iic hf,Set.compl_Iic,
      setIntegral_congr_fun measurableSet_Iic e₁.symm,setIntegral_congr_fun measurableSet_Ioi e₂.symm,
      integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hb]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div,
      ← sub_eq_add_neg,sub_ne_zero,ne_eq,inv_inj]
    intro h
    rw [h] at ha
    exact (not_lt_of_ge ha.le) hb
  have he : charFunDual (PrivLearn.Generic.laplace t) L = (∫ x, f x) / (2*(t : ℂ)) := by
    rw [charFunDual_apply, PrivLearn.Generic.laplace,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _,← integral_div]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
    dsimp only [f]
    rw [Complex.exp_add,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [he]
  exact div_ne_zero hne (by exact_mod_cast (show (2:ℝ)*t ≠ 0 by positivity))

private theorem vec_nonzero {d : ℕ} (t : ℝ) (ht : 0 < t) (L : StrongDual ℝ (Vec d)) :
    charFunDual (Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace t)) L ≠ 0 := by
  have hi : SigmaFinite (PrivLearn.Generic.laplace t) := by
    unfold PrivLearn.Generic.laplace
    infer_instance
  rw [charFunDual_pi]
  exact prod_ne_zero_iff.mpr fun i _ => lap_nonzero t ht _

private theorem inc_indep {d : ℕ} {g : Schedule} {μ : Measure (Trace d)}
    (hm : LaplaceMarginals g μ) (i : ℕ) :
    IndepFun (fun w : Trace d => w i - w (i+1)) (fun w => w (i+1)) μ := by
  let l : Fin (i+2) := ⟨i,by omega⟩
  have hne : l ≠ Fin.last (i+1) := by
    intro h
    have := congrArg Fin.val h
    simp [l] at this
  have h := (hm.2 (i+1)).1.indepFun hne
  unfold parts at h
  simpa [l] using h

private theorem inc_product {d : ℕ} {g : Schedule} {μ : Measure (Trace d)}
    (hm : LaplaceMarginals g μ) (i : ℕ) :
    charFunDual (Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace (g.t i))) =
      charFunDual (μ.map (fun w => w i - w (i+1))) *
      charFunDual (Measure.pi (fun _ : Fin d => PrivLearn.Generic.laplace (g.t (i+1)))) := by
  have hi := hm.1
  have h := (inc_indep hm i).charFunDual_map_fun_add_eq_mul
    (by fun_prop) (measurable_pi_apply _).aemeasurable
  simpa only [sub_add_cancel,(hm.2 i).2,(hm.2 (i+1)).2] using h

private theorem inc_equal {d : ℕ} {g h : Schedule} {μ ν : Measure (Trace d)}
    (hm : LaplaceMarginals g μ) (hn : LaplaceMarginals h ν)
    (i : ℕ) (hi : g.t i = h.t i) (hi' : g.t (i+1) = h.t (i+1)) :
    μ.map (fun w => w i - w (i+1)) = ν.map (fun w => w i - w (i+1)) := by
  have hμ := hm.1
  have hν := hn.1
  have hp := inc_product hm i
  rw [hi,hi'] at hp
  apply Measure.ext_of_charFunDual
  funext L
  refine mul_right_cancel₀ (vec_nonzero (h.t (i+1)) (h.pos _) L) ?_
  exact congrFun (hp.symm.trans (inc_product hn i)) L

private theorem parts_meas {d : ℕ} (n : ℕ) (i : Fin (n+1)) :
    Measurable (parts (d := d) n i) := by
  unfold parts
  split_ifs <;> fun_prop

private noncomputable def rebuild {d : ℕ} (n : ℕ) (z : Fin (n+1) → Vec d) : Trace d :=
  fun i => z (Fin.last n) - ∑ j ∈ Ico (min i n) n, -z (Fin.ofNat (n+1) j)

private theorem rebuild_meas {d : ℕ} (n : ℕ) : Measurable (rebuild (d := d) n) := by
  unfold rebuild
  fun_prop

private theorem rebuild_eq {d : ℕ} (w : Trace d) (n : ℕ) :
    rebuild n (fun i => parts n i w) = clip n w := by
  funext i
  have hs : (∑ j ∈ Ico (min i n) n, -parts n (Fin.ofNat (n+1) j) w) =
      w n - w (min i n) := by
    calc
      _ = ∑ j ∈ Ico (min i n) n, (w (j+1) - w j) := by
        refine sum_congr rfl (fun j hj => ?_)
        have h := (mem_Ico.mp hj).2
        have hj' : (Fin.ofNat (n+1) j).val = j := Nat.mod_eq_of_lt (by omega)
        simp only [parts,hj',if_neg h.ne,neg_sub]
      _ = _ := by
        rw [sum_Ico_eq_sub _ (min_le_right i n),sum_range_sub,sum_range_sub]
        abel
  simp only [rebuild,hs,clip]
  simp [parts]

private theorem law_of_parts {d : ℕ} {μ : Measure (Trace d)} {n : ℕ}
    (hi : iIndepFun (parts (d := d) n) μ) :
    μ.map (clip n) = (Measure.pi (fun i => μ.map (parts n i))).map (rebuild n) := by
  rw [← hi.map_fun_eq_pi_map (fun i => (parts_meas n i).aemeasurable),
     Measure.map_map (rebuild_meas n) (measurable_pi_lambda _ (parts_meas n))]
  congr 1
  funext w
  exact (rebuild_eq w n).symm

theorem solution {d : ℕ} (g h : Schedule)
    (μ ν : Measure (Trace d)) (hm : LaplaceMarginals g μ) (hn : LaplaceMarginals h ν)
    (n : ℕ) (he : ∀ i ≤ n, g.t i = h.t i) :
    μ.map (clip n) = ν.map (clip n) := by
  rw [law_of_parts (hm.2 n).1, law_of_parts (hn.2 n).1]
  have hl (i : Fin (n+1)) : μ.map (parts n i) = ν.map (parts n i) := by
    unfold parts
    by_cases hi : i.val = n
    · simp only [if_pos hi,(hm.2 n).2,(hn.2 n).2,he n le_rfl]
    · simp only [if_neg hi]
      exact inc_equal hm hn i.val (he _ (by omega)) (he _ (by omega))
  simp_rw [hl]
