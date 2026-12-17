-- Prove2me | solution 1 for TargetingNoTransfers.uniform_assignment_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:03:56.061164+00:00
-- url     : https://prove2.me/submissions/6971b92d-b27c-4534-8840-221ad1229d19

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

theorem solution {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N) (hsr : SolvesOuter GP sr) (r : Fin R) :
    ∀ B : Finset (Fin N),
      ∑ i ∈ B, GP.s i * etaGroup GP r i +
      ∑ i ∈ Bᶜ, GP.s i * maxOther (fun k => etaGroup GP k i) r ≤
        ∑ l, groupValue GP l (sr l) := by
  classical
  intro B
  obtain ⟨k,hk⟩ := best_rivals GP hGP r
  let f (i : Fin N) := if i ∈ B then r else k i
  let u (l : Fin R) : Pt N := mk (fun i => if f i = l then GP.s i else 0)
  have hn (l i) : 0 ≤ u l i := by
    dsimp [u,mk]; split <;> simp [(hGP.2.2.2.2.1 i).le]
  have hobj := hsr.2.2 u hn (fun i => by simp [u,mk])
  apply le_trans _ hobj
  apply le_trans _ (Finset.sum_le_sum fun l _ => uniform_lower GP hGP l (u l) (hn l))
  rw [Finset.sum_comm]
  simp only [u,mk,WithLp.ofLp_toLp,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [← Finset.sum_add_sum_compl B (fun i => GP.s i * etaGroup GP (f i) i)]
  apply le_of_eq
  congr 1
  · apply Finset.sum_congr rfl; intro i hi; simp [f,hi]
  · apply Finset.sum_congr rfl; intro i hi; simp [f,Finset.mem_compl.mp hi,(hk i).2]
