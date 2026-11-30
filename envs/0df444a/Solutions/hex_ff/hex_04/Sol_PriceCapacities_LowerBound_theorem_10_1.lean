-- Prove2me | solution 1 for PriceCapacities.LowerBound.theorem_10_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T14:57:03.704864+00:00
-- url     : https://prove2.me/submissions/66a106f7-fa53-427a-940d-4ddb8f6aad52

import Mathlib
import Theorems.hex_c7.hex_12.Thm_PriceCapacities_LowerBound_lemma_10_4
import Theorems.hex_66.hex_9a.Thm_PriceCapacities_LowerBound_section_10_6_elementary_instance
import Theorems.hex_2e.hex_91.Thm_PriceCapacities_LowerBound_section_10_7_small_k_z_gt_two
import Theorems.hex_c3.hex_57.Thm_PriceCapacities_LowerBound_section_10_7_small_k_z_one_two

open PriceCapacities.LowerBound Real
noncomputable section

section Transport
variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private theorem transportedWeight (e : X ≃ᵢ Y) (P : WeightedSet X) :
    totalWeight (Finsupp.equivMapDomain e.toEquiv P) = totalWeight P := by
  classical
  simp [totalWeight, wsum, Finsupp.equivMapDomain]

private theorem transportedInput (e : X ≃ᵢ Y) (P : Finset X) :
    Finsupp.equivMapDomain e.toEquiv (unweighted P) =
      unweighted (P.map e.toEquiv.toEmbedding) := by
  classical
  change Finsupp.domCongr e.toEquiv (∑ x ∈ P, Finsupp.single x 1) = _
  rw [map_sum]
  simp only [unweighted, Finset.sum_map, Equiv.coe_toEmbedding]
  exact Finset.sum_congr rfl fun x _ => Finsupp.equivMapDomain_single _ _ _

private theorem transportedCost (e : X ≃ᵢ Y) {k : ℕ} (z : ℝ) (P : WeightedSet X)
    (C : Fin k → X) (h : Fin k → ℝ) :
    capCost z (Finsupp.equivMapDomain e.toEquiv P) (fun i => e (C i)) h = capCost z P C h := by
  classical
  unfold capCost
  congr 1
  ext v
  change (∃ a, IsLoadAssignment _ _ a ∧ v = assignmentCost _ _ _ a) ↔ _
  have hfeas (a : Y → Fin k → ℝ) :
      IsLoadAssignment (Finsupp.equivMapDomain e.toEquiv P) h a ↔
        IsLoadAssignment P h (fun x => a (e x)) := by
    unfold IsLoadAssignment
    change ((∀ y i, 0 ≤ a y i) ∧
      (∀ y ∈ P.support.map e.toEquiv.toEmbedding, ∑ i, a y i = (P (e.symm y) : ℝ)) ∧
      ∀ i, ∑ y ∈ P.support.map e.toEquiv.toEmbedding, a y i = h i) ↔ _
    simp only [Finset.forall_mem_map, Finset.sum_map, Equiv.coe_toEmbedding,
      IsometryEquiv.coe_toEquiv, IsometryEquiv.symm_apply_apply]
    rw [e.surjective.forall]
  have hcost (a : Y → Fin k → ℝ) :
      assignmentCost z (Finsupp.equivMapDomain e.toEquiv P) (fun i => e (C i)) a =
        assignmentCost z P C (fun x => a (e x)) := by
    simp [assignmentCost, Finsupp.equivMapDomain, e.dist_eq]
  constructor
  · rintro ⟨a, ha, hv⟩
    exact ⟨fun x => a (e x), (hfeas a).mp ha, hv.trans (hcost a)⟩
  · rintro ⟨a, ha, hv⟩
    refine ⟨fun y => a (e.symm y), (hfeas _).mpr ?_, ?_⟩
    · simpa using ha
    · rw [hcost]
      simpa using hv

private theorem pullbackCoreset (e : X ≃ᵢ Y) {k : ℕ} {z ε : ℝ} (P Q : WeightedSet X)
    (hc : IsCapacitatedCoreset k z ε (Finsupp.equivMapDomain e.toEquiv P)
      (Finsupp.equivMapDomain e.toEquiv Q)) : IsCapacitatedCoreset k z ε P Q := by
  obtain ⟨hm, hc⟩ := hc
  refine ⟨by simpa only [transportedWeight] using hm, ?_⟩
  intro C h hh
  have htest := hc (fun i => e (C i)) h (by simpa only [transportedWeight] using hh)
  simpa only [transportedCost] using htest
end Transport

/-- Finitely many distinct sites on a circle of any positive radius. -/
private theorem circleSites (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ w : Fin m → EuclideanSpace ℝ (Fin 2), (∀ j, ‖w j‖ = R) ∧ Function.Injective w := by
  let t (j : Fin m) : ℝ := (j.val : ℝ) / (m + 1)
  let v (j : Fin m) : ℂ := ⟨t j, Real.sqrt (1 - (t j)^2)⟩
  let E := Complex.orthonormalBasisOneI.repr
  refine ⟨fun j => R • E (v j), ?_, ?_⟩
  · intro j
    have ht : 0 ≤ t j := by dsimp [t]; positivity
    have hle : t j ≤ 1 := by
      apply (div_le_one₀ (by positivity : 0 < (m : ℝ) + 1)).2
      have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
      linarith
    have hs : 0 ≤ 1 - (t j)^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hle)]
    have hv : ‖v j‖ = 1 := by
      rw [Complex.norm_def]
      simp only [v, Complex.normSq_apply, ← sq]
      rw [Real.sq_sqrt hs]
      norm_num
    rw [norm_smul, E.norm_map, hv, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  · intro a b hab
    have hv := E.injective ((smul_right_injective _ hR.ne') hab)
    have ht := congrArg Complex.re hv
    change (a.val : ℝ) / (m+1) = (b.val : ℝ) / (m+1) at ht
    apply Fin.ext
    exact_mod_cast (div_left_inj' (by positivity : (m:ℝ)+1 ≠ 0)).mp ht

private def Hard (k z : ℕ) (ε B : ℝ) : Prop :=
  ∃ (dim : ℕ) (P : Finset (EuclideanSpace ℝ (Fin dim))),
    (k : ℝ) / ε ≤ (P.card : ℝ) ∧ ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin dim)),
      IsCapacitatedCoreset k (z : ℝ) ε (unweighted P) Q → B ≤ (size Q : ℝ)

private theorem hardMono {k z : ℕ} {ε a b : ℝ} (H : Hard k z ε b) (h : a ≤ b) :
    Hard k z ε a := by
  obtain ⟨d, P, hP, hQ⟩ := H
  exact ⟨d, P, hP, fun Q hc => h.trans (hQ Q hc)⟩

private theorem elementaryHard (z k : ℕ) (hz : 1 ≤ z) (hk : 2 ≤ k)
    (ε : ℝ) (he : 0 < ε) (he' : ε < 1 / 4) : Hard k z ε k := by
  classical
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨w, hw, hinj⟩ := circleSites ⌈1 / ε⌉₊
    (R := (4 * k : ℝ) ^ (-(1 / (z : ℝ)))) (by positivity)
  obtain ⟨_, hP, _, _, hQ⟩ := section_10_6_elementary_instance z hz k hk ε he he'
    (fun _ => w) (fun _ => hw) (fun _ => hinj)
  let X := EuclideanSpace ℝ (Fin k ⊕ Fin 2)
  let e := (stdOrthonormalBasis ℝ X).repr.toIsometryEquiv
  let S := elemInstance (fun _ : Fin k => w)
  refine ⟨_, S.map e.toEquiv.toEmbedding, by simpa [S] using hP, ?_⟩
  intro Q hcore
  let q := Finsupp.equivMapDomain e.toEquiv.symm Q
  have hq : Finsupp.equivMapDomain e.toEquiv q = Q := by
    ext y
    simp [q]
  have hh := pullbackCoreset e (unweighted S) q (by
    rw [transportedInput, hq]
    exact hcore)
  have hs := hQ q hh
  change k ≤ (Q.support.map e.toEquiv.symm.toEmbedding).card at hs
  exact_mod_cast (by simpa [size] using hs : k ≤ size Q)

private def capacitatedRate (z k : ℕ) (ε : ℝ) : ℝ :=
  if z ≤ 2 then
    (k : ℝ) * ε ^ (-2 : ℝ) * min ((k : ℝ) ^ ((z : ℝ) / 2)) (ε ^ (-(z : ℝ)))
  else
    (k : ℝ) * ε ^ (-(z : ℝ)) * min (k : ℝ) (ε ^ (-2 : ℝ))

/-- The two optimizing scales of Section 10.2, with the loss from H written
explicitly. For the powers 1 and 2 the selected separation stays below sqrt k. -/
private theorem grid_optimize_separation (z : ℕ) (k ε L κ : ℝ) (hz : 1≤z) (hk : 4≤k)
    (he : 0<ε) (hL : 1≤L) (hκ : 0<κ) (hκ₁ : κ≤1)
    (hallow : ε*2*L^(z+20)≤κ) :
    let rate := if z≤2 then k*ε^(-2:ℝ)*min (k^((z:ℝ)/2)) (ε^(-(z:ℝ)))
      else k*ε^(-(z:ℝ))*min k (ε^(-2:ℝ))
    ∃ t : ℝ, 2≤t ∧ ε*t*L^(z+20)≤κ ∧
      (κ/L^(z+20))^z*rate ≤ k*ε^(-2:ℝ)*min k (t^2)*t^((z:ℝ)-2) := by
  intro rate
  let H := L^(z+20)
  let b := κ/H
  let T := b/ε
  have hH := one_le_pow₀ hL (n:=z+20)
  have hH₀ : 0<H := by dsimp [H]; positivity
  have hb : 0<b := div_pos hκ hH₀
  have hb₁ : b≤1 := (div_le_one₀ hH₀).2 (hκ₁.trans hH)
  have hk₀ : 0<k := by linarith
  have ht : 2≤T := (le_div_iff₀ he).2 ((le_div_iff₀ hH₀).2 (by linarith only [hallow]))
  have hT : 0<T := by linarith
  have hεT : ε*T*H=κ := by dsimp [T,b]; field_simp
  have hK : 2 ≤ sqrt k := (le_sqrt (by norm_num) hk₀.le).2 (by linarith)
  have hpos : 0≤k*ε^(-2:ℝ) := by positivity
  by_cases hsmall : z≤2
  · let t := min (sqrt k) T
    have ht₂ : 2≤t := le_min hK ht
    have ht₀ : 0<t := by linarith
    have hts : t ≤ sqrt k := min_le_left _ _
    have htT : t≤T := min_le_right _ _
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT he.le) hH₀.le
    have htk : t^2≤k := (pow_le_pow_left₀ ht₀.le hts 2).trans_eq (sq_sqrt hk₀.le)
    have hbase : b*min (sqrt k) (1/ε) ≤ t := le_min
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le).trans (mul_le_of_le_one_left (sqrt_nonneg k) hb₁))
      (by simpa only [T,mul_one_div] using mul_le_mul_of_nonneg_left (min_le_right (sqrt k) (1/ε)) hb.le)
    have hpow := pow_le_pow_left₀ (mul_nonneg hb.le (le_min (sqrt_nonneg k) (by positivity))) hbase z
    have hmin : (min (sqrt k) (1/ε))^z=min (k^((z:ℝ)/2)) (ε^(-(z:ℝ))) := by
      have hreal : (sqrt k)^z=k^((z:ℝ)/2) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast _ z,← Real.rpow_mul hk₀.le]
        congr 1; ring
      have hinv : (1/ε)^z=ε^(-(z:ℝ)) := by rw [one_div,inv_pow,Real.rpow_neg he.le,Real.rpow_natCast]
      by_cases hcmp : sqrt k ≤ 1/ε
      · rw [min_eq_left hcmp,← hreal,← hinv,min_eq_left (pow_le_pow_left₀ (sqrt_nonneg _) hcmp z)]
      · have hrev := le_of_not_ge hcmp
        rw [min_eq_right hrev,← hreal,← hinv,min_eq_right (pow_le_pow_left₀ (by positivity) hrev z)]
    rw [mul_pow,hmin] at hpow
    refine ⟨t,ht₂,hstep.trans_eq hεT,?_⟩
    change b^z*(if z≤2 then _ else _) ≤ _
    rw [if_pos hsmall,min_eq_right htk,mul_assoc (k*ε^(-2:ℝ)),
      show t^2*t^((z:ℝ)-2)=t^z by
        rw [← Real.rpow_two,← Real.rpow_add ht₀,show 2+((z:ℝ)-2)=(z:ℝ) by ring,Real.rpow_natCast]]
    nlinarith only [mul_le_mul_of_nonneg_left hpow hpos]
  · refine ⟨T,ht,hεT.le,?_⟩
    have hb₂ := pow_le_pow_left₀ hb.le hb₁ 2
    have heq : T^2=b^2*ε^(-2:ℝ) := by rw [Real.rpow_neg he.le,Real.rpow_two]; dsimp [T]; ring
    have hmin : b^2*min k (ε^(-2:ℝ)) ≤ min k (T^2) := by
      apply le_min
      · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg b)).trans
        nlinarith only [mul_le_mul_of_nonneg_right hb₂ hk₀.le]
      · rw [heq]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg b)
    have hpow : b^z*ε^(-(z:ℝ)) = (ε^(-2:ℝ)*b^2)*T^((z:ℝ)-2) := by
      rw [show T=b/ε from rfl,Real.div_rpow hb.le he.le,Real.rpow_sub hb,Real.rpow_sub he,Real.rpow_neg he.le,
        Real.rpow_neg he.le,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_two,Real.rpow_two]
      field_simp
    have hh := mul_le_mul_of_nonneg_left hmin (show 0≤k*ε^(-2:ℝ)*T^((z:ℝ)-2) by positivity)
    change b^z*(if z≤2 then _ else _) ≤ _
    rw [if_neg hsmall]
    calc
      _ = k*(b^z*ε^(-(z:ℝ)))*min k (ε^(-2:ℝ)) := by ring
      _ ≤ _ := by rw [hpow]; linarith only [hh]
/-- The full rate is at most k times the inverse precision to power z+2. -/
private theorem main_rate_ceiling (z : ℕ) {k ε : ℝ} (hk : 0≤k) (he : 0<ε) :
    (if z≤2 then k*ε^(-2:ℝ)*min (k^((z:ℝ)/2)) (ε^(-(z:ℝ)))
      else k*ε^(-(z:ℝ))*min k (ε^(-2:ℝ))) ≤ k*(1/ε)^(z+2) := by
  have h : ε^(-(z:ℝ))*ε^(-2:ℝ)=(1/ε)^(z+2) := by
    rw [← Real.rpow_add he,show -(z:ℝ)+(-2)=-((z+2:ℕ):ℝ) by push_cast; ring,Real.rpow_neg he.le,Real.rpow_natCast,one_div,inv_pow]
  split_ifs
  · calc
      _ ≤ k*ε^(-2:ℝ)*ε^(-(z:ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by rw [← h]; ring
  · calc
      _ ≤ k*ε^(-(z:ℝ))*ε^(-2:ℝ) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by rw [← h]; ring

private theorem coarse_scale_rate {ε κ L k r : ℝ} {z : ℕ} (he : 0<ε) (hκ : 0<κ) (hL : 1≤L)
    (hk : 0≤k) (hr : r≤k*(1/ε)^(z+2)) (hfail : κ≤ε*2*L^(z+20)) :
    (κ/2)^(z+2)*r/L^((z+20)*(z+2))≤k := by
  have hbase : κ/2*(1/ε)≤L^(z+20) := by
    rw [mul_one_div,div_le_iff₀ he]; linarith only [hfail]
  have hp := pow_le_pow_left₀ (by positivity) hbase (z+2)
  rw [mul_pow,← pow_mul] at hp
  apply (div_le_iff₀ (pow_pos (by linarith : 0<L) _)).2
  have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0≤(κ/2)^(z+2))
  nlinarith only [hh,mul_le_mul_of_nonneg_left hp hk]

private theorem fine_scale_rate {L κ c r r' : ℝ} {z p : ℕ} (hL : 1≤L) (hc : 0≤c)
    (h : (κ/L^(z+20))^z*r ≤ r') :
    (c*κ^z)*r/L^(p+(z+20)*z) ≤ c*r'/L^p := by
  rw [div_pow,← pow_mul] at h
  rw [pow_add]
  have h₀ : 0<L := by linarith
  apply (div_le_div_iff₀ (mul_pos (pow_pos h₀ _) (pow_pos h₀ _)) (pow_pos h₀ _)).2
  have h' : κ^z*r≤r'*L^((z+20)*z) := by
    calc
      _ = (κ^z/L^((z+20)*z)*r)*L^((z+20)*z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' hc) (pow_nonneg h₀.le p)]

private theorem section10_small_rates {k z : ℕ} (hk : 2≤k) (hk₁ : k≤3) {ε : ℝ} (he : 0<ε) :
    (z≤2 → capacitatedRate z k ε ≤ 9*ε^(-2:ℝ)) ∧
    (2<z → capacitatedRate z k ε ≤ 9*ε^(-(z:ℝ))) := by
  have hk' : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have hk₃ : (k:ℝ)≤3 := by exact_mod_cast hk₁
  constructor
  · intro hz
    have hz' : (z:ℝ)≤2 := by exact_mod_cast hz
    have hp : (k:ℝ)^((z:ℝ)/2)≤k := (Real.rpow_le_rpow_of_exponent_le hk' (by linarith : (z:ℝ)/2≤1)).trans_eq (Real.rpow_one _)
    unfold capacitatedRate
    rw [if_pos hz]
    calc
      _ ≤ 3*ε^(-2:ℝ)*3 := by gcongr; exact (min_le_left _ _).trans (hp.trans hk₃)
      _ = _ := by ring
  · intro hz
    unfold capacitatedRate
    rw [if_neg (by omega : ¬z≤2)]
    calc
      _ ≤ 3*ε^(-(z:ℝ))*3 := by gcongr; exact (min_le_left _ _).trans hk₃
      _ = _ := by ring



private theorem smallInstance (z : ℕ) (hz : 1 ≤ z) :
    ∃ V : ℝ, 0 < V ∧ ∃ s : ℕ, ∀ k : ℕ, (k = 2 ∨ k = 3) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        Hard k z ε (V * (if z ≤ 2 then ε ^ (-2 : ℝ) else ε ^ (-(z:ℝ))) /
          Real.log (Real.exp 1 * k / ε) ^ s) := by
  by_cases hz₂ : z ≤ 2
  · obtain ⟨V, hV, s, h⟩ := section_10_7_small_k_z_one_two z (by omega)
    refine ⟨V, hV, s, fun k hk ε he he' => ?_⟩
    simpa only [if_pos hz₂, Real.rpow_neg he.le, Real.rpow_two, Hard] using h k hk ε he he'
  · obtain ⟨V, hV, s, h⟩ := section_10_7_small_k_z_gt_two z (by omega)
    refine ⟨V, hV, s, fun k hk ε he he' => ?_⟩
    simpa only [if_neg hz₂, Real.rpow_neg he.le, Real.rpow_natCast, Hard] using h k hk ε he he'

private theorem assemble (z : ℕ) (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∃ q : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      Hard k z ε (c * capacitatedRate z k ε / Real.log (Real.exp 1 * k / ε) ^ q) := by
  obtain ⟨κ₀, hκ₀, C, hC, p, grid⟩ := lemma_10_4 z hz
  obtain ⟨V, hV, s, small⟩ := smallInstance z hz
  let κ := min 1 κ₀
  let fine := C * κ ^ z
  let coarse := (κ / 2) ^ (z + 2)
  let c := min (min fine coarse) (V / 9)
  let q := p + (z + 20) * z + (z + 20) * (z + 2) + s
  have hκ : 0 < κ := lt_min zero_lt_one hκ₀
  have hF : 0 < fine := by dsimp [fine]; positivity
  have hG : 0 < coarse := by dsimp [coarse]; positivity
  have hc : 0 < c := lt_min (lt_min hF hG) (by positivity)
  refine ⟨c, hc, q, ?_⟩
  intro k hk ε he he'
  let r := capacitatedRate z k ε
  let Λ := Real.log (Real.exp 1 * k / ε)
  have hΛ : 1 ≤ Λ := by
    have hke : ε ≤ (k : ℝ) := by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ he).2
        (mul_le_mul_of_nonneg_left hke (Real.exp_pos _).le))
  have hΛ₀ : 0 < Λ := by linarith
  have hr : 0 ≤ r := by dsimp [r,capacitatedRate]; split_ifs <;> positivity
  have weaker {u : ℝ} {j : ℕ} (hu : c ≤ u) (hj : j ≤ q) :
      c*r/Λ^q ≤ u*r/Λ^j := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hr) (pow_nonneg hΛ₀.le q)).trans
    exact div_le_div_of_nonneg_left (mul_nonneg (hc.le.trans hu) hr) (pow_pos hΛ₀ _) (pow_le_pow_right₀ hΛ hj)
  by_cases hk₄ : 4 ≤ k
  · by_cases hallow : ε*2*Λ^(z+20) ≤ κ
    · obtain ⟨t, ht, hprec, hrate⟩ := grid_optimize_separation z k ε Λ κ hz
        (by exact_mod_cast hk₄) he hΛ hκ (min_le_left _ _) hallow
      obtain ⟨d,P,hP,hQ⟩ := grid k hk₄ ε he he' t ht (hprec.trans (min_le_right _ _))
      refine ⟨d,P,hP,fun Q hcore => ?_⟩
      apply (weaker (u := fine) (j := p+(z+20)*z) ((min_le_left _ _).trans (min_le_left _ _))
        (by dsimp [q]; omega)).trans
      apply (fine_scale_rate (p:=p) hΛ hC.le hrate).trans
      simpa only [Real.rpow_neg he.le, Real.rpow_two, Λ, mul_assoc] using hQ Q hcore
    · apply hardMono (elementaryHard z k hz hk ε he he')
      apply (weaker (u := coarse) (j := (z+20)*(z+2)) ((min_le_left _ _).trans (min_le_right _ _))
        (by dsimp [q]; omega)).trans
      exact coarse_scale_rate he hκ hΛ (Nat.cast_nonneg k) (main_rate_ceiling z (Nat.cast_nonneg k) he)
        (le_of_not_ge hallow)
  · have hcase : k = 2 ∨ k = 3 := by omega
    apply hardMono (small k hcase ε he he')
    apply (weaker (u := V/9) (j := s) (min_le_right _ _) (by dsimp [q]; omega)).trans
    apply div_le_div_of_nonneg_right _ (pow_nonneg hΛ₀.le _)
    obtain ⟨hlo, hhi⟩ := section10_small_rates (z:=z) hk (by omega) he
    have hb : r ≤ 9 * (if z ≤ 2 then ε ^ (-2:ℝ) else ε ^ (-(z:ℝ))) := by
      split_ifs with h
      · exact hlo h
      · exact hhi (by omega)
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ V / 9)]

theorem solution (z : ℕ) (hz : 1 ≤ z) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ,
      ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        ∃ (dim : ℕ) (P : Finset (EuclideanSpace ℝ (Fin dim))),
          (k : ℝ) / ε ≤ (P.card : ℝ) ∧
          ∀ Q : WeightedSet (EuclideanSpace ℝ (Fin dim)),
            IsCapacitatedCoreset k (z : ℝ) ε (unweighted P) Q →
              (if z = 1 ∨ z = 2 then
                  c * k * (ε ^ 2)⁻¹ * min ((k : ℝ) ^ ((z : ℝ) / 2)) ((ε ^ z)⁻¹)
                    / Real.log (Real.exp 1 * k / ε) ^ L
                else
                  c * k * (ε ^ z)⁻¹ * min (k : ℝ) ((ε ^ 2)⁻¹)
                    / Real.log (Real.exp 1 * k / ε) ^ L) ≤ (size Q : ℝ) := by
  obtain ⟨c, hc, L, H⟩ := assemble z hz
  refine ⟨c, hc, L, ?_⟩
  intro k hk ε he he'
  obtain ⟨d, P, hP, hQ⟩ := H k hk ε he he'
  refine ⟨d, P, hP, fun Q hcore => ?_⟩
  have bound := hQ Q hcore
  by_cases h : z = 1 ∨ z = 2
  · simpa only [if_pos h, capacitatedRate, if_pos (show z ≤ 2 by omega),
      Real.rpow_neg he.le, Real.rpow_natCast, Real.rpow_two, mul_assoc] using bound
  · simpa only [if_neg h, capacitatedRate, if_neg (show ¬ z ≤ 2 by omega),
      Real.rpow_neg he.le, Real.rpow_natCast, Real.rpow_two, mul_assoc] using bound
