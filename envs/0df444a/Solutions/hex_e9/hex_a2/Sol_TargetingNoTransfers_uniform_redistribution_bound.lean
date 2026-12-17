-- Prove2me | solution 1 for TargetingNoTransfers.uniform_redistribution_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:03.548483+00:00
-- url     : https://prove2.me/submissions/3e478540-8c20-4d91-bd43-df7c9c68aaa6

import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

private lemma groups_ae {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) :
    ∀ᵐ θ ∂(GP.G r), θ ∈ simplex N := by
  have hmeas : MeasurableSet (simplex N) := by
    change MeasurableSet ({x : Pt N | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
    apply MeasurableSet.inter
    · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (ae_restrict_mem hmeas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma bounded_welfares {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (cap : Pt N) :
    BddAbove (objective1 (GP.G r) (GP.lam r) '' {x | IsFeasible1 (GP.G r) cap x}) := by
  classical
  obtain ⟨_,_,_,_,_,_,hlam,_⟩ := hGP
  obtain ⟨_, hnon, C, hC⟩ := hlam r
  have hAE := groups_ae GP r
  have hmax (θ : Pt N) (hθ : θ ∈ simplex N) (i : Fin N) : GP.lam r θ * θ i ≤ vGroup GP r i := by
    unfold vGroup
    refine le_csSup ?_ ⟨θ,hθ,rfl⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : t i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_right (hnon t ht) ht1).trans (hC t ht)
  have hpos (i : Fin N) : 0 ≤ vGroup GP r i := by
    have he : basisVec i ∈ simplex N := by
      constructor
      · intro j; simp [basisVec,mk]; split <;> norm_num
      · simp [basisVec,mk]
    exact (mul_nonneg (hnon _ he) (he.1 i)).trans (hmax _ he i)
  refine ⟨∑ i, vGroup GP r i * cap i, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hint (i : Fin N) := (hx.2.2 i).1.const_mul (vGroup GP r i)
  calc
    _ ≤ ∫ θ, ∑ i, vGroup GP r i * x θ i ∂(GP.G r) := by
      refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ (fun i _ => hint i)) ?_
      · filter_upwards [hAE] with θ ht
        exact mul_nonneg (hnon θ ht) (Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i) (hx.1 θ ht i))
      · filter_upwards [hAE] with θ ht
        simp only [dot,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmax θ ht i) (hx.1 θ ht i)
    _ = _ := integral_finsetSum _ (fun i _ => hint i)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hx.2.2 i).2 (hpos i)

private lemma weight_int {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (i : Fin N) : Integrable (fun θ => GP.lam r θ * θ i) (GP.G r) := by
  letI := hGP.2.2.2.2.2.1 r
  obtain ⟨hm,hn,C,hC⟩ := hGP.2.2.2.2.2.2.1 r
  apply Integrable.of_bound (by fun_prop) C
  filter_upwards [groups_ae GP r] with θ ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ ht) (ht.1 i))]
  have h1 : θ i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
  exact (mul_le_of_le_one_right (hn _ ht) h1).trans (hC _ ht)

private lemma eta_dot {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (z : Pt N) :
    objective1 (GP.G r) (GP.lam r) (fun _ => z) = ∑ i, z i * etaGroup GP r i := by
  unfold objective1 dot
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (weight_int GP hGP r i).mul_const (z i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const,mul_comm]; rfl

private lemma uniform_lower {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s : Pt N) (hs : ∀ i, 0 ≤ s i) :
    ∑ i, s i * etaGroup GP r i ≤ groupValue GP r s := by
  letI := hGP.2.2.2.2.2.1 r
  let hp := hGP.2.2.1 r
  let z := (GP.pi r)⁻¹ • s
  have hz : IsFeasible1 (GP.G r) z (fun _ => z) := by
    exact ⟨fun _ _ i => mul_nonneg (inv_nonneg.mpr hp.le) (hs i), fun _ _ _ _ => le_rfl,
      fun i => ⟨integrable_const _, by simp⟩⟩
  have h : objective1 (GP.G r) (GP.lam r) (fun _ => z) ≤ value1 (GP.G r) (GP.lam r) z :=
    le_csSup (bounded_welfares GP hGP r z) ⟨_,hz,rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h hp.le)
  rw [eta_dot GP hGP r z,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ GP.pi r * ((GP.pi r)⁻¹ * s i * _)
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

private lemma best_rivals {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (r : Fin R) :
    ∃ k : Fin N → Fin R, ∀ i, k i ≠ r ∧ etaGroup GP (k i) i = maxOther (fun l => etaGroup GP l i) r := by
  classical
  haveI : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.mpr hGP.2.1
  obtain ⟨l,hl⟩ := exists_ne r
  haveI : Nonempty {k : Fin R // k ≠ r} := ⟨l,hl⟩
  have H (i : Fin N) := exists_eq_ciSup_of_finite (f := fun k : {k : Fin R // k ≠ r} => etaGroup GP k.1 i)
  choose k hk using H
  exact ⟨fun i => (k i).1,fun i => ⟨(k i).2,hk i⟩⟩

private lemma gain {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (s d : Pt N) (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 0 ≤ d i) :
    groupValue GP r s + ∑ i, d i * etaGroup GP r i ≤ groupValue GP r (s+d) := by
  classical
  letI := hGP.2.2.2.2.2.1 r
  have hp := hGP.2.2.1 r
  let cap := (GP.pi r)⁻¹ • s
  let z := (GP.pi r)⁻¹ • d
  let newcap := (GP.pi r)⁻¹ • (s+d)
  let rebate := ∑ i, z i * etaGroup GP r i
  have he : GP.pi r * rebate = ∑ i, d i * etaGroup GP r i := by
    dsimp only [rebate]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro i _; change GP.pi r * ((GP.pi r)⁻¹ * d i * _) = _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hp.ne',one_mul]
  rw [← he,groupValue,groupValue,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply (le_sub_iff_add_le).mp
  apply csSup_le
  · refine ⟨_,(fun _ => 0),?_,rfl⟩
    exact ⟨fun _ _ _ => le_rfl,fun _ _ _ _ => le_rfl,fun i => ⟨by simp,by
      change (∫ _ : Pt N, (0:ℝ) ∂(GP.G r)) ≤ (GP.pi r)⁻¹ * s i
      simpa using mul_nonneg (inv_nonneg.mpr hp.le) (hs i)⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  apply le_sub_iff_add_le.mpr
  let y := fun θ => x θ + z
  have dadd (θ a b : Pt N) : dot θ (a+b) = dot θ a + dot θ b := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  have hy : IsFeasible1 (GP.G r) newcap y := by
    refine ⟨fun θ ht i => add_nonneg (hx.1 θ ht i) (mul_nonneg (inv_nonneg.mpr hp.le) (hd i)),?_,?_⟩
    · intro θ ht τ hτ
      simp only [y,dadd,add_le_add_iff_right]
      exact hx.2.1 θ ht τ hτ
    · intro i
      obtain ⟨hi,hle⟩ := hx.2.2 i
      refine ⟨hi.add (integrable_const _),?_⟩
      change (∫ θ, x θ i + z i ∂(GP.G r)) ≤ _
      rw [integral_add hi (integrable_const _), integral_const]; simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
      change _ ≤ (GP.pi r)⁻¹ * (s i + d i)
      rw [mul_add]; exact add_le_add hle le_rfl
  have hw (x' : Pt N → Pt N) (hi : ∀ i, Integrable (fun θ => x' θ i) (GP.G r)) :
      Integrable (fun θ => GP.lam r θ * dot θ (x' θ)) (GP.G r) := by
    obtain ⟨hm,hn,C,hC⟩ := hGP.2.2.2.2.2.2.1 r
    simp only [dot,Finset.mul_sum,← mul_assoc]
    apply integrable_finsetSum
    intro i _
    apply (hi i).bdd_mul (c := C) (by fun_prop)
    filter_upwards [groups_ae GP r] with θ ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ ht) (ht.1 i))]
    have h1 : θ i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_right (hn _ ht) h1).trans (hC _ ht)
  apply le_trans _ (le_csSup (bounded_welfares GP hGP r newcap) ⟨_,hy,rfl⟩)
  change objective1 _ _ x + (∑ i, z i * etaGroup GP r i) ≤ objective1 _ _ y
  rw [← eta_dot GP hGP r z]
  simp only [objective1,y,dadd,mul_add,integral_add (hw x (fun i => (hx.2.2 i).1)) (hw (fun _ => z) (fun i => integrable_const _)),le_refl]

theorem solution {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N) (hsr : SolvesOuter GP sr) (r : Fin R) :
    ∑ i, maxOther (fun k => etaGroup GP k i) r * sr r i ≤ groupValue GP r (sr r) := by
  classical
  obtain ⟨k,hk⟩ := best_rivals GP hGP r
  let d (l : Fin R) : Pt N := mk (fun i => if k i = l then sr r i else 0)
  let t (l : Fin R) := (if l = r then 0 else sr l) + d l
  have hd (l i) : 0 ≤ d l i := by dsimp [d,mk]; split <;> simp [hsr.1]
  have base (l i) : 0 ≤ (if l = r then (0 : Pt N) else sr l) i := by split <;> simp [hsr.1]
  have hfeas (i : Fin N) : ∑ l, t l i ≤ GP.s i := by
    calc
      _ = (∑ l, if l = r then 0 else sr l i) + sr r i := by
        have iden (l : Fin R) : t l i = (if l = r then 0 else sr l i) + (if k i = l then sr r i else 0) := by
          by_cases hl : l = r <;> simp [t,d,mk,hl]
        simp_rw [iden]; simp [Finset.sum_add_distrib]
      _ = ∑ l, sr l i := by
        conv => rhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
        simp only [if_pos rfl,if_true,add_zero]
        exact Finset.sum_congr rfl fun l hl => if_neg (Finset.ne_of_mem_erase hl)
      _ ≤ _ := hsr.2.1 i
  have ho := hsr.2.2 t (fun l i => add_nonneg (base l i) (hd l i)) hfeas
  have hg := Finset.sum_le_sum (s := Finset.univ) fun l _ => gain GP hGP l (if l = r then 0 else sr l) (d l) (base l) (hd l)
  have H := hg.trans ho
  rw [Finset.sum_add_distrib] at H
  have hdistr : (∑ l, ∑ i, d l i * etaGroup GP l i) = ∑ i, maxOther (fun k => etaGroup GP k i) r * sr r i := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    simp [d,mk,ite_mul,(hk i).2,mul_comm]
  rw [hdistr] at H
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)] at H
  conv at H => rhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  have hz : 0 ≤ groupValue GP r 0 := by simpa using uniform_lower GP hGP r 0 (fun _ => le_rfl)
  simp only [if_pos rfl] at H
  have eq : ∑ l ∈ Finset.univ.erase r, groupValue GP l (if l = r then 0 else sr l) =
      ∑ l ∈ Finset.univ.erase r, groupValue GP l (sr l) :=
    Finset.sum_congr rfl fun l hl => by rw [if_neg (Finset.ne_of_mem_erase hl)]
  rw [eq,if_true] at H
  linarith
