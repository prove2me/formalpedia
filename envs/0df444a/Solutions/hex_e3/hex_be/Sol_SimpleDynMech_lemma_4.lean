-- Prove2me | solution 1 for SimpleDynMech.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:14:21.443315+00:00
-- url     : https://prove2.me/submissions/31ec714d-b5ce-46b3-9601-0b23d3f015c3

import Definitions.hex_f7.hex_21.Def_SimpleDynMech_StepFunctions
import Theorems.hex_72.hex_32.Thm_NonsmoothNewton_Shared_isCompact_convexHull_of_isCompact_finiteDimensional

open SimpleDynMech MeasureTheory Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private noncomputable abbrev ν (μ : Measure ℝ) := μ.restrict D
private abbrev cuts (μ : Measure ℝ) : Set (Lp ℝ 1 (ν μ)) :=
  {z | ∃ a ∈ D, ∃ b : Bool, z = toL1 (ν μ) (singleStep a b)}

private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem validS (a : ℝ) (b : Bool) : MapsTo (singleStep a b) D D := by
  intro x _
  rcases srange a b x with h|h <;> simp_all [D]

private theorem mlp {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hm : MonotoneOn f D) (hb : MapsTo f D D) : MemLp f 1 (ν μ) := by
  apply (memLp_const (μ := ν μ) (p := 1) (1:ℝ)).mono (aemeasurable_restrict_of_monotoneOn measurableSet_Icc hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs,abs_of_nonneg (hb hx).1] using (hb hx).2

private theorem dct {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hm : ∀ n, MemLp (f n) 1 (ν μ)) (hg : MemLp g 1 (ν μ))
    (hb : ∀ n, MapsTo (f n) D D)
    (hlim : ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => toL1 (ν μ) (f n)) atTop (𝓝 (toL1 (ν μ) g)) := by
  simp only [toL1,dif_pos (hm _),dif_pos hg]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ hg).mpr
  simp only [eLpNorm_one_eq_lintegral_enorm,Pi.sub_apply,← ofReal_norm]
  apply tendsto_lintegral_norm_of_dominated_convergence (bound := fun _ => (1:ℝ)) (fun n => (hm n).1) (integrable_const _).hasFiniteIntegral
  · intro n
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Icc] with x hx
    simpa [Real.norm_eq_abs,abs_of_nonneg (hb n hx).1] using (hb n hx).2
  · filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Icc] with x hx using hlim x hx

private theorem compactCuts (μ : Measure ℝ) [IsFiniteMeasure μ] : IsCompact (cuts μ) := by
  classical
  apply isCompact_iff_isSeqCompact.mpr
  intro z hz
  choose a ha b hb using hz
  obtain ⟨c,hc,φ,hφ,hcφ⟩ := isCompact_Icc.tendsto_subseq ha
  have hK : IsCompact ({0,1} : Set ℝ) := (Set.toFinite _).isCompact
  obtain ⟨e,he,ψ,hψ,hψe⟩ := hK.tendsto_subseq (fun n => srange (a (φ n)) (b (φ n)) c)
  let ι := φ ∘ ψ
  have hι : StrictMono ι := hφ.comp hψ
  have hac : Tendsto (fun n => a (ι n)) atTop (𝓝 c) := hcφ.comp hψ.tendsto_atTop
  let strict := decide (e = 0)
  refine ⟨toL1 (ν μ) (singleStep c strict),⟨c,hc,strict,rfl⟩,ι,hι,?_⟩
  change Tendsto (fun n => z (ι n)) _ _
  simp only [hb]
  apply dct (fun n => mlp ((smono _ _).monotoneOn D) (validS _ _)) (mlp ((smono _ _).monotoneOn D) (validS _ _)) (fun n => validS _ _)
  intro x hx
  rcases lt_trichotomy x c with h|heq|h
  · have hh := hac.eventually (lt_mem_nhds h)
    have H (y : ℝ) (B : Bool) (hy : x < y) : singleStep y B x = 0 := by
      cases B <;> simp [singleStep,hy.not_ge,hy.not_gt]
    rw [H c strict h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with n hn using (H _ _ hn).symm
  · subst x
    have he' : singleStep c strict c = e := by
      rcases he with h|h
      · change e = 0 at h; simp [strict,h,singleStep]
      · change e = 1 at h; simp [strict,h,singleStep]
    rw [he']
    exact hψe
  · have hh := hac.eventually (gt_mem_nhds h)
    have H (y : ℝ) (B : Bool) (hy : y < x) : singleStep y B x = 1 := by
      cases B <;> simp [singleStep,hy,hy.le]
    rw [H c strict h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with n hn using (H _ _ hn).symm

private theorem levelCut {f : ℝ → ℝ} (hm : MonotoneOn f D) (z : ℝ) :
    ∃ a ∈ D, ∃ b : Bool, ∀ x ∈ D, singleStep a b x = if z ≤ f x then 1 else 0 := by
  classical
  let s := {x : ℝ | x ∈ D ∧ z ≤ f x}
  by_cases hn : s.Nonempty
  · have hbd : BddBelow s := ⟨0,fun x hx => hx.1.1⟩
    let a := sInf s
    have ha : a ∈ D := ⟨le_csInf hn (fun x hx => hx.1.1),by
      obtain ⟨v,hv⟩ := hn
      exact (csInf_le hbd hv).trans hv.1.2⟩
    refine ⟨a,ha,decide (¬ z ≤ f a),?_⟩
    intro x hx
    rcases lt_trichotomy x a with hl|he|hg
    · have hh : ¬ z ≤ f x := fun hh => hl.not_ge (csInf_le hbd (show x ∈ s from ⟨hx,hh⟩))
      by_cases h : z ≤ f a <;> simp [singleStep,h,hl.not_ge,hl.not_gt,hh]
    · subst x
      by_cases h : z ≤ f a <;> simp [singleStep,h]
    · obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hn hg
      have hh := hy.2.trans (hm hy.1 hx hyx.le)
      by_cases h : z ≤ f a <;> simp [singleStep,h,hg,hg.le,hh]
  · refine ⟨1,by simp [D],true,?_⟩
    intro x hx
    have h : ¬ z ≤ f x := fun hh => hn ⟨x,hx,hh⟩
    simp [singleStep,h,hx.2.not_gt]

private theorem data_eq_sum {μ : Measure ℝ} {n : ℕ} (w : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, MemLp (f i) 1 (ν μ)) :
    toL1 (ν μ) (fun x => ∑ i, w i * f i x) = ∑ i, w i • toL1 (ν μ) (f i) := by
  have h (i) := (hf i).const_smul (w i)
  have hsum := memLp_finsetSum' Finset.univ (fun i _ => h i)
  rw [show (fun x => ∑ i, w i * f i x) = ∑ i, w i • f i by ext x; simp [Finset.sum_apply]]
  simp only [toL1,dif_pos hsum,dif_pos (hf _)]
  apply Lp.ext
  filter_upwards [hsum.coeFn_toLp,Lp.coeFn_fun_finsetSum Finset.univ (fun i => w i • (hf i).toLp (f i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i) ((hf i).toLp (f i))),
    ae_all_iff.mpr (fun i => (hf i).coeFn_toLp)] with x h₁ h₂ h₃ h₄
  simp only [h₁,h₂,Finset.sum_apply,Pi.smul_apply,h₃,h₄]

private theorem density {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hm : MonotoneOn f D) (hb : MapsTo f D D) :
    toL1 (ν μ) f ∈ closure (convexHull ℝ (cuts μ)) := by
  classical
  choose a ha b he using fun (z : ℝ) => levelCut hm z
  let c (n : ℕ) (i : Fin (n+1)) := ((i.val+1 : ℕ):ℝ)/(n+1:ℝ)
  let F (n : ℕ) (i : Fin (n+1)) := singleStep (a (c n i)) (b (c n i))
  let w (n : ℕ) := ((n+1 : ℝ))⁻¹
  let g (n : ℕ) (x : ℝ) := ∑ i, w n * F n i x
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hsum (n : ℕ) : ∑ _i : Fin (n+1), w n = 1 := by simp [w,ne_of_gt (show (0:ℝ) < n+1 by positivity)]
  have hgm (n : ℕ) : MonotoneOn (g n) D := by
    intro x hx y hy hxy
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw n))
  have hgb (n : ℕ) : MapsTo (g n) D D := by
    intro x hx
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw n) ((validS _ _ hx).1)),
      (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw n) ((validS _ _ hx).2))).trans (hsum n).le⟩
  have hgh (n : ℕ) : toL1 (ν μ) (g n) ∈ convexHull ℝ (cuts μ) := by
    rw [show g n = _ from rfl, data_eq_sum (fun _ => w n) (F n) (fun i => mlp ((smono _ _).monotoneOn D) (validS _ _))]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => hw n) (hsum n)
    exact fun i _ => subset_convexHull ℝ _ ⟨_,ha _,_,rfl⟩
  apply mem_closure_of_tendsto (dct (fun n => mlp (hgm n) (hgb n)) (mlp hm hb) hgb ?_) (Eventually.of_forall hgh)
  intro x hx
  have ge (n : ℕ) : g n x = w n * ⌊(n+1:ℝ) * f x⌋₊ := by
    let k := ⌊(n+1:ℝ) * f x⌋₊
    have hk : k ≤ n+1 := by
      apply Nat.floor_le_of_le
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left (hb hx).2 (show (0:ℝ) ≤ n+1 by positivity)]
    have hh (i : Fin (n+1)) : F n i x = if i.val < k then 1 else 0 := by
      unfold F
      rw [he _ x hx]
      congr 1
      apply propext
      change ((i.val+1 : ℕ):ℝ)/(n+1:ℝ) ≤ f x ↔ i.val + 1 ≤ k
      rw [div_le_iff₀ (by positivity),Nat.le_floor_iff (mul_nonneg (by positivity) (hb hx).1),mul_comm]
    simp only [g,hh,← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (1:ℝ) else 0)]
    have hfilter : (Finset.range (n+1)).filter (fun j => j < k) = Finset.range k := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    simp [← Finset.sum_filter,hfilter,k]
  simp_rw [ge]
  have hlow (n : ℕ) : f x - w n ≤ w n * (⌊(n+1:ℝ)*f x⌋₊:ℝ) := by
    unfold w
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity),sub_mul,inv_mul_cancel₀ (by positivity)]
    linarith [Nat.lt_floor_add_one ((n+1:ℝ)*f x)]
  have hhi (n : ℕ) : w n * (⌊(n+1:ℝ)*f x⌋₊:ℝ) ≤ f x := by
    unfold w
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (f x)]
    exact Nat.floor_le (mul_nonneg (by positivity) (hb hx).1)
  have hw0 : Tendsto w atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (tendsto_const_nhds (x := f x)).sub hw0) tendsto_const_nhds hlow hhi

private theorem padStep {n : ℕ} {f : ℝ → ℝ} (hf : HasAtMostSteps n f) :
    HasAtMostSteps (n+1) f := by
  obtain ⟨a,b,w,ha,hw,he⟩ := hf
  refine ⟨Fin.cons 0 a,Fin.cons false b,Fin.cons 0 w,?_,?_,?_⟩
  · exact Fin.cases (by simp) (by simpa using ha)
  · exact Fin.cases (by simp) (by simpa using hw)
  · intro x hx
    simpa [Fin.sum_univ_succ] using he x hx

private theorem stepsOfFamily {ι : Type} [Fintype ι] {n : ℕ} {f : ℝ → ℝ} (hn : Fintype.card ι ≤ n)
    (a : ι → ℝ) (b : ι → Bool) (w : ι → ℝ) (ha : ∀ i, a i ∈ D) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ x ∈ D, f x = ∑ i, w i * singleStep (a i) (b i) x) : HasAtMostSteps n f := by
  classical
  induction n,hn using Nat.le_induction with
  | base =>
    let e := (Fintype.equivFin ι).symm
    refine ⟨a ∘ e,b ∘ e,w ∘ e,fun i => ha _,fun i => hw _,?_⟩
    intro x hx
    exact (he x hx).trans (e.sum_comp (fun i => w i * singleStep (a i) (b i) x)).symm
  | succ _ _ ih => exact padStep ih

private theorem sparse {k : ℕ} {B : Set ((Fin k → ℝ) × ℝ)} {z : (Fin k → ℝ) × ℝ}
    (hz : z ∈ convexHull ℝ B)
    (hopt : ∀ y ∈ convexHull ℝ B, y.1 = z.1 → y.2 ≤ z.2) :
    ∃ n ≤ k+1, ∃ (p : Fin n → (Fin k → ℝ) × ℝ) (w : Fin n → ℝ),
      (∀ i, p i ∈ B) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = z := by
  classical
  obtain ⟨ι,inst,p,w,hp,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have hd : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = k+1 := by simp [Module.finrank_prod,Module.finrank_pi]
  have hc := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (range p))) 1)
  rw [hd] at hc
  have hn : Fintype.card ι ≤ k+1 := by
    by_contra! hh
    have hcard : Fintype.card ι = (k+1)+1 := by omega
    let A : AffineBasis ι ℝ ((Fin k → ℝ) × ℝ) :=
      ⟨p, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (hd ▸ hcard)⟩
    have hzint : z ∈ interior (convexHull ℝ (range A)) := by
      rw [A.interior_convexHull]
      intro i
      have H := A.coord_apply_combination_of_mem (Finset.mem_univ i) hs
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at H
      change A.coord i (∑ j, w j • p j) = _ at H
      rw [he] at H
      exact H.symm ▸ hw i
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzint)
    let y : (Fin k → ℝ) × ℝ := (z.1,z.2+ε/2)
    have hy : y ∈ Metric.ball z ε := by
      simp [y,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hε,hε,half_lt_self]
    have bad := hopt y (convexHull_mono (show range A ⊆ B from hp) (hball hy)) rfl
    dsimp [y] at bad
    linarith
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hn,p ∘ e,w ∘ e,fun i => hp ⟨_,rfl⟩,fun i => (hw _).le,?_,?_⟩
  · exact (e.sum_comp w).trans hs
  · exact (e.sum_comp (fun i => w i • p i)).trans he

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ)
    (J : Lp ℝ 1 (μ.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ)
    (G : Fin k → Lp ℝ 1 (μ.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (b : Fin k → ℝ)
    (hfeas : ∃ h : ℝ → ℝ, IsL4Feasible μ G b h) :
    ∃ hstar : ℝ → ℝ, IsL4Feasible μ G b hstar ∧
      (∀ h : ℝ → ℝ, IsL4Feasible μ G b h →
        J (toL1 (μ.restrict (Icc (0 : ℝ) 1)) h) ≤ J (toL1 (μ.restrict (Icc (0 : ℝ) 1)) hstar)) ∧
      HasAtMostSteps (k + 1) hstar ∧
      (HasExactlySteps (k + 1) hstar → hstar 1 = 1) := by
  classical
  let L := (ContinuousLinearMap.pi G).prod J
  let B := L '' cuts μ
  let C := convexHull ℝ B
  let F := C ∩ {y | ∀ i, y.1 i ≤ b i}
  have hC : IsCompact C := NonsmoothNewton.Shared.isCompact_convexHull_of_isCompact_finiteDimensional
    ((compactCuts μ).image L.continuous)
  have hF : IsCompact F := hC.inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const))
  have imageC {h : ℝ → ℝ} (hf : IsL4Feasible μ G b h) : L (toL1 (ν μ) h) ∈ F := by
    refine ⟨?_,hf.2.2⟩
    have hmem := mem_closure_image L.continuous.continuousAt (density hf.1 hf.2.1)
    rw [← hC.isClosed.closure_eq]
    convert hmem using 1
    exact congrArg closure (L.toLinearMap.image_convexHull (cuts μ)).symm
  obtain ⟨h₀,h₀f⟩ := hfeas
  obtain ⟨z,hz,hmax⟩ := hF.exists_isMaxOn ⟨_,imageC h₀f⟩ continuous_snd.continuousOn
  obtain ⟨n,hn,p,w,hp,hw,hs,he⟩ := sparse hz.1 (fun y hy eq => hmax ⟨hy,fun i => eq ▸ hz.2 i⟩)
  have hh (i) : ∃ a ∈ D, ∃ b : Bool, L (toL1 (ν μ) (singleStep a b)) = p i := by
    obtain ⟨_,⟨a,ha,b,rfl⟩,h⟩ := hp i
    exact ⟨a,ha,b,h⟩
  choose a ha t hat using hh
  let g (x : ℝ) := ∑ i, w i * singleStep (a i) (t i) x
  have hg : L (toL1 (ν μ) g) = z := by
    rw [show g = _ from rfl,data_eq_sum w (fun i => singleStep (a i) (t i)) (fun i => mlp ((smono _ _).monotoneOn D) (validS _ _)),map_sum]
    simpa only [map_smul,hat] using he
  have hgg : IsL4Feasible μ G b g := by
    refine ⟨fun x hx y hy hxy => Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw i)),?_,?_⟩
    · intro x hx
      exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((validS _ _ hx).1)),
        (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) ((validS _ _ hx).2))).trans hs.le⟩
    · intro i
      exact (show G i (toL1 (ν μ) g) = z.1 i from congrArg (fun y => y.1 i) hg).le.trans (hz.2 i)
  refine ⟨g,hgg,fun h hf => ?_,stepsOfFamily (by simpa using hn) a t w ha hw (fun _ _ => rfl),?_⟩
  · have H := hmax (imageC hf)
    rw [← hg] at H
    exact H
  · intro hex
    by_contra hbad
    let active (i : Fin n) := singleStep (a i) (t i) 1 = 1
    have hmiss : ∃ i, ¬ active i := by
      by_contra! h
      exact hbad (by simpa [g,show ∀ i, singleStep (a i) (t i) 1 = 1 from h] using hs)
    obtain ⟨i,hi⟩ := hmiss
    have hcard := Fintype.card_subtype_lt hi
    rw [Fintype.card_fin] at hcard
    apply hex.2 k (by omega)
    apply stepsOfFamily (ι := {i // active i}) (by omega) (fun i => a i) (fun i => t i) (fun i => w i) (fun i => ha _) (fun i => hw _)
    intro x hx
    have h := Fintype.sum_subtype_add_sum_subtype active (fun i => w i * singleStep (a i) (t i) x)
    have hzero (j : {i // ¬ active i}) : singleStep (a j) (t j) x = 0 := by
      have htop := srange (a j) (t j) 1
      have hn := j.property
      change singleStep (a j) (t j) 1 ≠ 1 at hn
      have he : singleStep (a j) (t j) 1 = 0 := htop.resolve_right hn
      have hx' := smono (a j) (t j) hx.2
      rw [he] at hx'
      exact le_antisymm hx' ((validS _ _ hx).1)
    simpa only [hzero,mul_zero,Finset.sum_const_zero,add_zero] using h.symm
