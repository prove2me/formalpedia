-- Prove2me | solution 1 for ExPostPrivacy.optimal_overlap_potential
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:39:01.905522+00:00
-- url     : https://prove2.me/submissions/2f513eb6-98f6-4e7c-9c8d-6e0e8563dede

import Definitions.hex_17.hex_b4.Def_ExPostPrivacy_Concurrent
open MeasureTheory ProbabilityTheory ExPostPrivacy Finset
open scoped ENNReal NNReal
noncomputable section

private def wt (x u v : ℝ) := if x = 1 then u/2 else (x*u-v)/(x^2-1)
private theorem wt_nn {x u v : ℝ} (h : 1 ≤ x) (hu : 0 ≤ u) (hv : v ≤ x*u) :
    0 ≤ wt x u v := by
  unfold wt
  split
  · positivity
  · exact div_nonneg (by linarith) (by nlinarith)

private theorem wt_id {x u v : ℝ} (h : 1 ≤ x) (hu : u ≤ x*v) (hv : v ≤ x*u) :
    x * wt x u v + wt x v u = u := by
  by_cases he : x = 1
  · subst x
    simp only [one_mul] at hu hv
    simp [wt,hu.antisymm hv]
  have hh : 0 < x^2-1 := by nlinarith [lt_of_le_of_ne h (Ne.symm he)]
  simp only [wt,if_neg he]
  field_simp
  ring

private theorem wt_same {x : ℝ} (h : 1 ≤ x) (u : ℝ) :
    wt x u u = u / (1+x) := by
  by_cases he : x = 1
  · subst x
    norm_num [wt]
  have hh : 0 < x^2-1 := by nlinarith [lt_of_le_of_ne h (Ne.symm he)]
  have ht : 0 < 1+x := by linarith
  rw [wt,if_neg he]
  field_simp
  ring

private theorem wt_coeff {x a b : ℝ} (s t : ℝ) :
    a * wt x s t + b * wt x t s = wt x a b * s + wt x b a * t := by
  by_cases he : x = 1
  · simp only [wt,if_pos he]; ring
  simp only [wt,if_neg he]
  ring

variable {k : ℕ}

private def alt (f g : Fin k → ℝ) (S : Finset (Fin k)) :=
  ∏ i, if i ∈ S then f i else g i

private theorem alt_eq (f g : Fin k → ℝ) (S : Finset (Fin k)) :
    alt f g S = (∏ i ∈ S, f i) * ∏ i ∈ Sᶜ, g i := by
  rw [alt,prod_ite]
  rw [show {x ∈ (univ : Finset (Fin k)) | x ∉ S} = Sᶜ by ext; simp]
  simp

private theorem alt_prod (f g : Fin k → ℝ) :
    ∑ S ∈ (univ : Finset (Fin k)).powerset, alt f g S = ∏ i, (f i + g i) := by
  rw [prod_add]
  simp only [alt_eq,compl_eq_univ_sdiff]

private theorem alt_mul (f g a b : Fin k → ℝ) (S : Finset (Fin k)) :
    alt f g S * alt a b S = alt (fun i => f i * a i) (fun i => g i * b i) S := by
  unfold alt
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => by split <;> rfl)

private theorem alt_nn {f g : Fin k → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (S : Finset (Fin k)) : 0 ≤ alt f g S :=
  prod_nonneg fun i _ => by split; exact hf i; exact hg i

private def coef (x u v : Fin k → ℝ) (i : Fin k) := wt (x i) (u i) (v i)

private def rr (x : Fin k → ℝ) (e : ℝ) (S : Finset (Fin k)) :=
  min (alt x 1 S) (e * alt 1 x S)

private def valR (x : Fin k → ℝ) (e : ℝ) (u v : Fin k → ℝ) :=
  ∑ S ∈ (univ : Finset (Fin k)).powerset, rr x e S * alt (coef x u v) (coef x v u) S

private theorem val_le (x : Fin k → ℝ) (e : ℝ) (u v : Fin k → ℝ)
    (hx : ∀ i, 1 ≤ x i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, u i ≤ x i * v i) (g : ∀ i, v i ≤ x i * u i) :
    valR x e u v ≤ min (∏ i,u i) (e * ∏ i,v i) := by
  have h0 := alt_nn (f := coef x u v) (g := coef x v u)
    (fun i => wt_nn (hx i) (hu i) (g i)) (fun i => wt_nn (hx i) (hv i) (h i))
  unfold valR
  apply le_min
  · refine le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (h0 S)) ?_
    simp_rw [alt_mul]
    rw [alt_prod]
    exact le_of_eq (prod_congr rfl (fun i _ => by
      simp only [Pi.one_apply,one_mul,coef]
      exact wt_id (hx i) (h i) (g i)))
  · refine le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (h0 S)) ?_
    simp_rw [mul_assoc,alt_mul]
    rw [← mul_sum,alt_prod]
    refine le_of_eq (congrArg (e*·) (prod_congr rfl (fun i _ => ?_)))
    simp only [Pi.one_apply,one_mul,coef]
    rw [add_comm,wt_id (hx i) (g i) (h i)]

private theorem val_start (ε δ : Fin k → ℝ) (E : ℝ) (he : ∀ i, 0 ≤ ε i) :
    1-optimalDelta ε δ E = valR (fun i => Real.exp (ε i)) (Real.exp E)
      (fun i => 1-δ i) (fun i => 1-δ i) := by
  let x := fun i => Real.exp (ε i)
  let r := ∏ i, (1-δ i)
  let Z := ∏ i, (1+x i)
  have hx (i) : 1 ≤ x i := Real.one_le_exp_iff.mpr (he i)
  have hz : Z ≠ 0 := ne_of_gt (prod_pos (fun i _ => by unfold x; positivity))
  have hh (S : Finset (Fin k)) : alt (coef x (fun i => 1-δ i) (fun i => 1-δ i))
      (coef x (fun i => 1-δ i) (fun i => 1-δ i)) S = r / Z := by
    simp only [alt,ite_self,coef,wt_same (hx _)]
    exact prod_div_distrib _ _
  have hp : ∑ S ∈ (univ : Finset (Fin k)).powerset, alt x 1 S = Z := by
    rw [alt_prod]
    exact prod_congr rfl (fun i _ => add_comm _ _)
  have hm (S : Finset (Fin k)) :
      max (Real.exp (∑ i ∈ S, ε i) - Real.exp (E + ∑ i ∈ Sᶜ, ε i)) 0 =
        alt x 1 S - rr x (Real.exp E) S := by
    simp only [rr,alt_eq,Pi.one_apply,prod_const_one,one_mul,mul_one,Real.exp_add,Real.exp_sum,x]
    generalize (∏ i ∈ S, Real.exp (ε i)) = p
    generalize Real.exp E * (∏ i ∈ Sᶜ, Real.exp (ε i)) = q
    exact show max (p-q) 0 = p - min p q by
      rcases le_total p q with h|h
      · rw [max_eq_right (by linarith),min_eq_left h]; ring
      · rw [max_eq_left (by linarith),min_eq_right h]
  unfold optimalDelta
  dsimp only
  change 1 - (1 - r + r / Z * _) = valR x (Real.exp E) (fun i => 1-δ i) (fun i => 1-δ i)
  unfold valR
  simp_rw [hm,hh]
  rw [sum_sub_distrib,hp, ← sum_mul]
  field_simp
  ring

private theorem alt_update (x u v : Fin k → ℝ) (i : Fin k) (s t : ℝ) (S : Finset (Fin k)) :
    alt (coef x (Function.update u i s) (Function.update v i t))
      (coef x (Function.update v i t) (Function.update u i s)) S =
      (if i ∈ S then wt (x i) s t else wt (x i) t s) *
        ∏ j ∈ univ.erase i, if j ∈ S then coef x u v j else coef x v u j := by
  unfold alt
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [coef]
  · refine prod_congr rfl fun j hj => ?_
    simp [coef,Function.update_of_ne (mem_erase.mp hj).1]

private theorem rr_order (x : Fin k → ℝ) (e : ℝ)
    (hx : ∀ i, 1 ≤ x i) (he : 0 ≤ e)
    (i : Fin k) (S : Finset (Fin k)) (hi : i ∉ S) :
    0 ≤ rr x e (insert i S) ∧ 0 ≤ rr x e S ∧
    rr x e (insert i S) ≤ x i * rr x e S ∧ rr x e S ≤ x i * rr x e (insert i S) := by
  have h1 : (insert i S)ᶜ = Sᶜ.erase i := by ext j; simp
  have hh (j) := le_trans zero_le_one (hx j)
  have hp : 0 ≤ ∏ j ∈ S, x j := prod_nonneg fun j _ => hh j
  have hq : 0 ≤ ∏ j ∈ Sᶜ.erase i, x j := prod_nonneg fun j _ => hh j
  have hi' := mem_compl.mpr hi
  have ge : 1 ≤ x i * x i := one_le_mul_of_one_le_of_one_le (hx i) (hx i)
  simp only [rr,alt_eq,Pi.one_apply,prod_const_one,mul_one,one_mul,h1,prod_insert hi]
  rw [← mul_prod_erase Sᶜ x hi']
  have hh' : 0 ≤ x i := hh i
  refine ⟨le_min (by positivity) (by positivity), le_min hp (by positivity),?_,?_⟩
  · rw [mul_min_of_nonneg _ _ hh']
    apply min_le_min le_rfl
    calc
      _ ≤ x i*x i*(e * ∏ j ∈ Sᶜ.erase i, x j) := le_mul_of_one_le_left (by positivity) ge
      _ = _ := by ring
  · rw [mul_min_of_nonneg _ _ hh']
    apply min_le_min
    · rw [← mul_assoc]; exact le_mul_of_one_le_left hp ge
    · exact le_of_eq (by ring)

private theorem val_lin (x : Fin k → ℝ) (e : ℝ) (u v : Fin k → ℝ)
    (hx : ∀ i, 1 ≤ x i) (he : 0 ≤ e)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, u i ≤ x i * v i) (g : ∀ i, v i ≤ x i * u i) (i : Fin k) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ s t, valR x e (Function.update u i s)
      (Function.update v i t) = a*s+b*t := by
  let D := (univ.erase i).powerset
  let W := fun S : Finset (Fin k) =>
    ∏ j ∈ univ.erase i, if j ∈ S then coef x u v j else coef x v u j
  have hW (S) : 0 ≤ W S := by
    apply prod_nonneg
    intro j _
    split
    · exact wt_nn (hx j) (hu j) (g j)
    · exact wt_nn (hx j) (hv j) (h j)
  have hn {S} (hs : S ∈ D) : i ∉ S :=
    fun hi => notMem_erase i _ (mem_powerset.mp hs hi)
  refine ⟨∑ S ∈ D, wt (x i) (rr x e (insert i S)) (rr x e S) * W S,
    ∑ S ∈ D, wt (x i) (rr x e S) (rr x e (insert i S)) * W S,?_,?_,?_⟩
  · refine sum_nonneg fun S hS => mul_nonneg ?_ (hW S)
    obtain ⟨ha,_,_,hb⟩ := rr_order x e hx he i S (hn hS)
    exact wt_nn (hx i) ha hb
  · refine sum_nonneg fun S hS => mul_nonneg ?_ (hW S)
    obtain ⟨_,ha,hb,_⟩ := rr_order x e hx he i S (hn hS)
    exact wt_nn (hx i) ha hb
  intro s t
  unfold valR
  rw [← insert_erase (mem_univ i),sum_powerset_insert (notMem_erase _ _),← sum_add_distrib,
    sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hW' : W (insert i S) = W S := by
    refine prod_congr rfl fun j hj => ?_
    simp [(mem_erase.mp hj).1]
  rw [alt_update,alt_update,if_neg (hn hS),if_pos (mem_insert_self _ _)]
  change rr x e S * (_ * W S) + rr x e (insert i S) * (_ * W (insert i S)) = _
  rw [hW']
  linear_combination W S * (wt_coeff (x := x i) (a := rr x e (insert i S)) (b := rr x e S) s t)

private theorem val_mono (x : Fin k → ℝ) (e : ℝ) (u v u' v' : Fin k → ℝ)
    (hx : ∀ i, 1 ≤ x i) (he : 0 ≤ e)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, u i ≤ x i * v i) (g : ∀ i, v i ≤ x i * u i)
    (h' : ∀ i, u' i ≤ x i * v' i) (g' : ∀ i, v' i ≤ x i * u' i)
    (hu' : u ≤ u') (hv' : v ≤ v') : valR x e u v ≤ valR x e u' v' := by
  let f (S : Finset (Fin k)) (i : Fin k) := if i ∈ S then u' i else u i
  let d (S : Finset (Fin k)) (i : Fin k) := if i ∈ S then v' i else v i
  suffices ∀ S, valR x e u v ≤ valR x e (f S) (d S) by simpa [f,d] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [f,d]
  | @insert i S hi ih =>
    obtain ⟨a,b,ha,hb,hab⟩ := val_lin x e (f S) (d S) hx he
      (fun j => by unfold f; split; exact (hu j).trans (hu' j); exact hu j)
      (fun j => by unfold d; split; exact (hv j).trans (hv' j); exact hv j)
      (fun j => by by_cases hj : j ∈ S <;> simp [f,d,hj,h j,h' j])
      (fun j => by by_cases hj : j ∈ S <;> simp [f,d,hj,g j,g' j]) i
    have h0 := hab (f S i) (d S i)
    rw [Function.update_eq_self,Function.update_eq_self,
      show f S i = u i by simp [f,hi],show d S i = v i by simp [d,hi]] at h0
    have hf : f (insert i S) = Function.update (f S) i (u' i) := by
      ext j; by_cases hj : j = i <;> simp [hj,f]
    have hd : d (insert i S) = Function.update (d S) i (v' i) := by
      ext j; by_cases hj : j = i <;> simp [hj,d]
    refine ih.trans ?_
    rw [h0,hf,hd,hab]
    gcongr
    · exact hu' i
    · exact hv' i

private theorem finite_rel {x : ℝ} (hx : 0 ≤ x) {s t : ℝ≥0∞} (ht : t ≠ ⊤)
    (h : s ≤ ENNReal.ofReal x * t) : s.toReal ≤ x*t.toReal := by
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hx] at H

private theorem val_meas (x : Fin k → ℝ) (e : ℝ) :
    Measurable (fun z : (Fin k → ℝ≥0∞) × (Fin k → ℝ≥0∞) =>
      ENNReal.ofReal (valR x e (fun i => (z.1 i).toReal) (fun i => (z.2 i).toReal))) := by
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_sum
  intro S _
  apply Measurable.const_mul
  apply Finset.measurable_fun_prod
  intro i _
  by_cases hi : i ∈ S <;> by_cases he : x i = 1 <;> simp only [hi,coef,wt,he,if_true,if_false] <;> fun_prop


theorem solution {k : ℕ} (ε δ : Fin k → ℝ) (he : ∀ i, 0 ≤ ε i) (hd : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1) (E : ℝ) (hE : 0 ≤ E) :
    0 ≤ optimalDelta ε δ E ∧ ∃ F : (Fin k → ℝ≥0∞) → (Fin k → ℝ≥0∞) → ℝ≥0∞, Measurable (Function.uncurry F) ∧
    ENNReal.ofReal (1-optimalDelta ε δ E) ≤ F (fun i => ENNReal.ofReal (1-δ i)) (fun i => ENNReal.ofReal (1-δ i)) ∧
    (∀ u v u' v' : Fin k → ℝ≥0∞,
      (∀ i, u i ≠ ⊤ ∧ v i ≠ ⊤ ∧ u i ≤ ENNReal.ofReal (Real.exp (ε i)) * v i ∧ v i ≤ ENNReal.ofReal (Real.exp (ε i)) * u i) →
      (∀ i, u' i ≠ ⊤ ∧ v' i ≠ ⊤ ∧ u' i ≤ ENNReal.ofReal (Real.exp (ε i)) * v' i ∧ v' i ≤ ENNReal.ofReal (Real.exp (ε i)) * u' i) →
      u ≤ u' → v ≤ v' → F u v ≤ F u' v') ∧
    ∀ u v, (∀ i, u i ≠ ⊤ ∧ v i ≠ ⊤ ∧ u i ≤ ENNReal.ofReal (Real.exp (ε i)) * v i ∧ v i ≤ ENNReal.ofReal (Real.exp (ε i)) * u i) →
    F u v ≤ (∏ i, u i) ⊓ (ENNReal.ofReal (Real.exp E) * ∏ i, v i) ∧
    ∀ i, ∃ a b : ℝ≥0∞, ∀ s t : ℝ≥0∞, s ≠ ⊤ → t ≠ ⊤ → s ≤ ENNReal.ofReal (Real.exp (ε i)) * t →
      t ≤ ENNReal.ofReal (Real.exp (ε i)) * s → F (Function.update u i s) (Function.update v i t) = a*s + b*t := by
  let x := fun i => Real.exp (ε i)
  let e := Real.exp E
  let tr (u : Fin k → ℝ≥0∞) (i : Fin k) := (u i).toReal
  have hx (i) : 1 ≤ x i := Real.one_le_exp_iff.mpr (he i)
  have hx0 (i) : 0 ≤ x i := (Real.exp_pos _).le
  have he0 : 0 ≤ e := le_trans zero_le_one (Real.one_le_exp_iff.mpr hE)
  have hn (i) : 0 ≤ 1 - δ i := sub_nonneg.mpr (hd i).2
  have h1 : 1 - optimalDelta ε δ E ≤ 1 := by
    rw [val_start _ _ _ he]
    have h (i) := le_mul_of_one_le_left (hn i) (hx i)
    refine (val_le x e _ _ hx hn hn h h).trans ((min_le_left _ _).trans ?_)
    exact prod_le_one (fun i _ => hn i) (fun i _ => sub_le_self _ (hd i).1)
  refine ⟨by linarith,fun u v => ENNReal.ofReal (valR x e (tr u) (tr v)),val_meas _ _,?_,?_,?_⟩
  · rw [val_start _ _ _ he]
    simp only [tr,ENNReal.toReal_ofReal (hn _),x,e,le_refl]
  · intro u v u' v' h h' h1 h2
    apply ENNReal.ofReal_le_ofReal
    exact val_mono _ _ _ _ _ _ hx he0 (fun i => ENNReal.toReal_nonneg) (fun i => ENNReal.toReal_nonneg)
      (fun i => finite_rel (hx0 _) (h i).2.1 (h i).2.2.1)
      (fun i => finite_rel (hx0 _) (h i).1 (h i).2.2.2)
      (fun i => finite_rel (hx0 _) (h' i).2.1 (h' i).2.2.1)
      (fun i => finite_rel (hx0 _) (h' i).1 (h' i).2.2.2)
      (fun i => ENNReal.toReal_mono (h' i).1 (h1 i))
      (fun i => ENNReal.toReal_mono (h' i).2.1 (h2 i))
  intro u v h
  have U (i) : 0 ≤ tr u i := ENNReal.toReal_nonneg
  have V (i) : 0 ≤ tr v i := ENNReal.toReal_nonneg
  have H (i) := finite_rel (hx0 i) (h i).2.1 (h i).2.2.1
  have G (i) := finite_rel (hx0 i) (h i).1 (h i).2.2.2
  constructor
  · have hl := ENNReal.ofReal_le_ofReal (val_le x e _ _ hx U V H G)
    rw [ENNReal.ofReal_min, ENNReal.ofReal_mul he0,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => U i),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => V i)] at hl
    simpa only [tr,ENNReal.ofReal_toReal (h _).1,ENNReal.ofReal_toReal (h _).2.1] using hl
  intro i
  obtain ⟨a,b,ha,hb,hab⟩ := val_lin x e _ _ hx he0 U V H G i
  refine ⟨ENNReal.ofReal a, ENNReal.ofReal b,?_⟩
  intro s t hs ht _ _
  have htr (p : Fin k → ℝ≥0∞) (z : ℝ≥0∞) :
      tr (Function.update p i z) = Function.update (tr p) i z.toReal := by
    ext j
    by_cases hj : j = i <;> simp [tr,hj]
  dsimp only
  rw [htr,htr,hab,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb,ENNReal.ofReal_toReal hs, ENNReal.ofReal_toReal ht]

