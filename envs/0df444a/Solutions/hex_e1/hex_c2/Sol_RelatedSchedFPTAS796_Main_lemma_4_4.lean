-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T06:58:28.507894+00:00
-- url     : https://prove2.me/submissions/0b6f8d7b-1eb9-4ab7-a2ae-7a8b0fcd650e

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_82.hex_2e.Def_RelatedSchedFPTAS796_Main_Algorithm1
import Definitions.hex_0a.hex_b5.Def_RelatedSchedFPTAS796_Main_RandomPartition
import Definitions.hex_f4.hex_20.Def_RelatedSchedFPTAS796_Main_Problems

open scoped ENNReal
open scoped Pointwise

namespace RelatedSchedFPTAS796.Main

private theorem mapM_const_apply {α β : Type} (p : PMF β) (indices : List α) (out : List β) :
    (indices.mapM fun _ => p) out =
      if out.length = indices.length then (out.map p).prod else 0 := by
  classical
  induction indices generalizing out with
  | nil =>
    rw [List.mapM_nil]
    change (PMF.pure ([] : List β)) out = _
    cases out <;> simp [PMF.pure_apply]
  | cons i indices ih =>
    rw [List.mapM_cons]
    change (p.bind fun a => (indices.mapM fun _ => p).map (List.cons a)) out = _
    cases out with
    | nil => simp [PMF.bind_apply, PMF.map_apply]
    | cons x xs =>
      rw [PMF.bind_apply, tsum_eq_single x]
      · simp only [PMF.map_apply, List.cons.injEq, true_and, List.length_cons,
          Nat.succ.injEq, List.map_cons, List.prod_cons]
        rw [tsum_eq_single xs]
        · simp only [if_true]
          rw [ih]
          split_ifs <;> simp_all
        · intro ys hy
          simp [Ne.symm hy]
      · intro y hy
        simp [PMF.map_apply, Ne.symm hy]

private theorem labels_eq_of_getD {N : ℕ} {labels : List ℕ} {f : Fin N → ℕ}
    (hlen : labels.length = N) (h : (fun i : Fin N => labels.getD i.val 0) = f) :
    labels = List.ofFn f := by
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi hi'
    have hiN : i < N := hlen ▸ hi
    have hh := congrFun h ⟨i, hiN⟩
    simpa [List.getD_eq_getElem, hi] using hh

private theorem random_partition_point_mass (N K : ℕ) (f : Fin N → ℕ) :
    randomPartition N K f = ∏ i, uniformLabel K (f i) := by
  classical
  rw [randomPartition, PMF.map_apply, tsum_eq_single (List.ofFn f)]
  · have h : (fun i : Fin N => (List.ofFn f).getD i.val 0) = f := by
      funext i
      simp [i.isLt]
    rw [if_pos h.symm, mapM_const_apply]
    simp [List.prod_ofFn]
  · intro v hv
    by_cases hlen : v.length = N
    · have hneq : f ≠ (fun i : Fin N => v.getD i.val 0) :=
        fun heq => hv (labels_eq_of_getD hlen heq.symm)
      rw [if_neg hneq]
    · rw [mapM_const_apply]
      simp [hlen]

private theorem random_partition_uniform (N K : ℕ) (hK : 0 < K) :
    let _ : Nonempty (Fin N → Fin K) := ⟨fun _ => ⟨0, hK⟩⟩
    randomPartition N K =
      (PMF.uniformOfFintype (Fin N → Fin K)).map (fun a i => (a i).val) := by
  classical
  let _ : Nonempty (Fin N → Fin K) := ⟨fun _ => ⟨0, hK⟩⟩
  let coeLabel : (Fin N → Fin K) → (Fin N → ℕ) := fun a i => (a i).val
  change randomPartition N K = (PMF.uniformOfFintype _).map coeLabel
  have coeLabel_injective : Function.Injective coeLabel := by
    intro a b hab
    funext i
    exact Fin.ext (congrFun hab i)
  apply PMF.ext
  intro f
  rw [random_partition_point_mass, PMF.map_apply]
  by_cases hf : ∀ i, f i < K
  · let a : Fin N → Fin K := fun i => ⟨f i, hf i⟩
    have ha : f = coeLabel a := rfl
    rw [tsum_eq_single a]
    · rw [if_pos ha, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
      have hconst (i : Fin N) : uniformLabel K (f i) = (K : ℝ≥0∞)⁻¹ := by
        rw [uniformLabel, dif_pos hK]
        simpa only [Finset.card_range] using
          (PMF.uniformOfFinset_apply_of_mem ⟨0, Finset.mem_range.mpr hK⟩
            (Finset.mem_range.mpr (hf i)))
      simp only [hconst, Fin.prod_const, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
    · intro b hb
      exact if_neg (fun heq => hb (coeLabel_injective (heq.symm.trans ha)))
  · push Not at hf
    obtain ⟨i, hi⟩ := hf
    have hz : uniformLabel K (f i) = 0 := by
      rw [uniformLabel, dif_pos hK]
      exact PMF.uniformOfFinset_apply_of_notMem ⟨0, Finset.mem_range.mpr hK⟩
        (fun hh => (not_lt.mpr hi) (Finset.mem_range.mp hh))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    symm
    refine ENNReal.tsum_eq_zero.mpr fun a => if_neg ?_
    intro h
    apply not_lt.mpr hi
    rw [h]
    exact (a i).isLt

private theorem random_partition_event_mass (N K : ℕ) (hK : 0 < K)
    (E : Set (Fin N → ℕ)) :
    (randomPartition N K).toOuterMeasure E =
      ENNReal.ofReal (partitionProb N K (fun f => (fun i => (f i).val) ∈ E)) := by
  classical
  let _ : Nonempty (Fin N → Fin K) := ⟨fun _ => ⟨0, hK⟩⟩
  rw [random_partition_uniform N K hK, PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype,
    PMF.toOuterMeasure_uniformOfFinset_apply, partitionProb, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    Nat.cast_pow]
  simp only [Fintype.card_fin]
  congr 1

private theorem piProj_preserves_approximation {d : ℕ} (ℓ C₁ c₁ : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (B : Multiset ℕ) (q₀ : ℚ)
    (T : Finset (Fin (d - dPrime κ q + 1) → ℚ))
    (x : Fin (d - dPrime κ q + 1) → ℚ) (hx : x ∈ T)
    (z : Fin (d - dPrime κ q) → ℝ)
    (hz : ∀ t, z t ≤ (recTargets ℓ κ q B t.castSucc : ℝ))
    (hclose : ∀ t, |(x t.castSucc : ℝ) - z t| ≤
      cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀ t.castSucc) :
    ∃ y ∈ piProj ℓ C₁ c₁ κ q B q₀ T, ∀ t, |(y t : ℝ) - z t| ≤
      cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀ t.castSucc := by
  classical
  let y := fun t : Fin (d - dPrime κ q) =>
    min (x t.castSucc) (recTargets ℓ κ q B t.castSucc)
  have hfilter : ∀ t : Fin (d - dPrime κ q),
      (x t.castSucc : ℝ) ≤ (recTargets ℓ κ q B t.castSucc : ℝ) +
        cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀ t.castSucc := by
    intro t
    linarith [hz t, (abs_le.mp (hclose t)).2]
  refine ⟨y, ?_, ?_⟩
  · unfold piProj
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hfilter⟩, rfl⟩
  · intro t
    have hnonneg := (abs_nonneg _).trans (hclose t)
    simp only [y, Rat.cast_min]
    apply abs_le.mpr
    refine ⟨?_, ?_⟩
    · apply le_sub_iff_add_le.mpr
      exact le_min (by linarith [(abs_le.mp (hclose t)).1]) (by linarith [hz t])
    · exact (sub_le_sub_right (min_le_left _ _) _).trans (abs_le.mp (hclose t)).2

/- Concentration helpers from the checked workspace proof of Lemma 4.3. -/
private theorem partitionProb_eq {N k : ℕ} (E : (Fin N → Fin k) → Prop) [DecidablePred E] :
    partitionProb N k E = ((Finset.univ.filter E).card : ℝ) / (k : ℝ) ^ N := by
  unfold partitionProb
  have h := Finset.filter_congr_decidable Finset.univ E (Classical.decPred E)
  exact congrArg (fun s : Finset (Fin N → Fin k) => (s.card : ℝ) / (k : ℝ) ^ N) h

private theorem partitionMoment {N k : ℕ} (hk : 0 < k) (Y : Finset (Fin N)) (j : Fin k) :
    (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) / (k : ℝ) ^ N ≤
      (2 : ℝ) ^ ((3 / 2 : ℝ) * (Y.card : ℝ) / k) := by
  classical
  let w (i : Fin N) (c : Fin k) : ℝ := if i ∈ Y ∧ c = j then 2 else 1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hprod (f : Fin N → Fin k) : ∏ i, w i (f i) = (2 : ℝ) ^ partCount f Y j := by
    have hf : (Finset.univ.filter (fun i => i ∈ Y ∧ f i = j)) = Y.filter (fun i => f i = j) := by
      ext i
      simp
    simp [w, Finset.prod_ite, hf, partCount]
  have hw (i : Fin N) : (∑ c, w i c) = k * (if i ∈ Y then (1 + 1 / (k : ℝ)) else 1) := by
    by_cases hi : i ∈ Y
    · have hw' (c : Fin k) : w i c = 1 + if c = j then 1 else 0 := by
        by_cases h : c = j <;> norm_num [w, hi, h]
      simp [hw', hi, Finset.sum_add_distrib, mul_add, hkR.ne']
    · simp [w, hi]
  have hvalue : (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) =
      (k : ℝ) ^ N * (1 + 1 / (k : ℝ)) ^ Y.card := by
    simp_rw [← hprod]
    rw [← Fintype.prod_sum, Finset.prod_congr rfl (fun i _ => hw i), Finset.prod_mul_distrib]
    simp [Finset.prod_const]
  rw [hvalue, mul_div_cancel_left₀ _ (pow_ne_zero _ hkR.ne')]
  calc
    (1 + 1 / (k : ℝ)) ^ Y.card ≤ Real.exp (1 / k) ^ Y.card :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))) _
    _ = Real.exp ((Y.card : ℝ) / k) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (Y.card : ℝ) / k) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      have hlog : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm : 0 ≤ (Y.card : ℝ) / k := by positivity
      calc
        (Y.card : ℝ) / k = (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (Y.card : ℝ) / k) := by ring
        _ ≤ Real.log 2 * ((3 / 2 : ℝ) * (Y.card : ℝ) / k) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)

private theorem partitionBound {N k : ℕ} (hk : 0 < k) (q t a : ℝ) (Y : Finset (Fin N))
    (hmoment : ∀ j : Fin k, (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) / (k : ℝ) ^ N ≤
        (2 : ℝ) ^ a)
    (hqk : 0 < (k : ℝ) / q) (ht : a + Real.logb 2 ((k : ℝ) / q) ≤ t) :
    1 - q ≤ partitionProb N k (fun f => ∀ j, (partCount f Y j : ℝ) ≤ t) := by
  classical
  let good (f : Fin N → Fin k) : Prop := ∀ j, (partCount f Y j : ℝ) ≤ t
  let bad := Finset.univ.filter (fun f => ¬ good f)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  have htotal : (Finset.univ.filter good).card + bad.card = k ^ N := by
    simpa [bad, Fintype.card_fun] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N → Fin k))) good)
  have hcount (f : Fin N → Fin k) : (if ¬ good f then (2 : ℝ) ^ t else 0) ≤
      ∑ j : Fin k, (2 : ℝ) ^ partCount f Y j := by
    by_cases hf : good f
    · rw [if_neg (not_not.mpr hf)]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    · rw [if_pos hf]
      change ¬ (∀ j, (partCount f Y j : ℝ) ≤ t) at hf
      push Not at hf
      obtain ⟨j, hj⟩ := hf
      trans (2 : ℝ) ^ partCount f Y j
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj.le
      · exact Finset.single_le_sum (f := fun j => (2 : ℝ) ^ partCount f Y j)
          (fun _ _ => by positivity) (Finset.mem_univ j)
  have hs : (bad.card : ℝ) * (2 : ℝ) ^ t ≤ (k : ℝ) * ((k : ℝ) ^ N * (2 : ℝ) ^ a) := by
    calc
      _ = ∑ f : Fin N → Fin k, if ¬ good f then (2 : ℝ) ^ t else 0 := by
        rw [← Finset.sum_filter]
        simp [bad, nsmul_eq_mul]
      _ ≤ ∑ f : Fin N → Fin k, ∑ j : Fin k, (2 : ℝ) ^ partCount f Y j :=
        Finset.sum_le_sum (fun f _ => hcount f)
      _ = ∑ j : Fin k, ∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j := Finset.sum_comm
      _ ≤ ∑ _j : Fin k, (k : ℝ) ^ N * (2 : ℝ) ^ a := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        simpa [mul_comm] using (div_le_iff₀ (pow_pos hkR N)).mp (hmoment j)
      _ = _ := by simp [nsmul_eq_mul]
  have hcompare : (k : ℝ) * (2 : ℝ) ^ a ≤ q * (2 : ℝ) ^ t := by
    have hq : 0 < q := (div_pos_iff.mp hqk).resolve_right (fun h => hkR.not_gt h.1) |>.2
    have hh := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) ht
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hqk] at hh
    calc
      _ = q * ((2 : ℝ) ^ a * ((k : ℝ) / q)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hq.le
  have hbad : (bad.card : ℝ) ≤ q * (k : ℝ) ^ N := by
    apply le_of_mul_le_mul_right _ hkt
    calc
      _ ≤ (k : ℝ) ^ N * ((k : ℝ) * (2 : ℝ) ^ a) := by convert hs using 1; ring
      _ ≤ (k : ℝ) ^ N * (q * (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hcompare (by positivity)
      _ = _ := by ring
  have htotalR : ((Finset.univ.filter good).card : ℝ) + bad.card = (k : ℝ) ^ N := by
    exact_mod_cast htotal
  have hprob : 1 - q ≤ ((Finset.univ.filter good).card : ℝ) / (k : ℝ) ^ N := by
    apply (le_div_iff₀ (pow_pos hkR N)).2
    nlinarith
  rw [partitionProb_eq]
  exact hprob

private theorem partition_count_of_ceiling_gap {N k : ℕ} (hk : 0 < k)
    (Y : Finset (Fin N)) (q a α κ : ℝ) (hq : 0 < q)
    (hA : 4 ≤ a / q) (hα : 1 ≤ α) (hkceil : (k : ℝ) ≤ 2 * a)
    (hκ : 0 ≤ κ) (hgap : 6 * a * Real.logb 2 (a / q) ≤ κ)
    (hY : (Y.card : ℝ) ≤ α * κ) :
    1 - q ≤ partitionProb N k
      (fun f => ∀ j, (partCount f Y j : ℝ) ≤ 2 * (α * κ / k)) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hapos : 0 < a / q := by linarith
  have hqk : 0 < (k : ℝ) / q := div_pos hkr hq
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one h2]
    norm_num
  have hL : 2 ≤ Real.logb 2 (a / q) := by
    calc
      (2 : ℝ) = Real.logb 2 4 := hlog4.symm
      _ ≤ _ := Real.logb_le_logb_of_le h2 (by norm_num) hA
  have hklog : Real.logb 2 ((k : ℝ) / q) ≤ 1 + Real.logb 2 (a / q) := by
    have hinput : (k : ℝ) / q ≤ 2 * (a / q) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hkceil hq.le
    have h := Real.logb_le_logb_of_le h2 hqk hinput
    rwa [Real.logb_mul (by norm_num) hapos.ne', Real.logb_self_eq_one h2] at h
  have hμ : 3 * Real.logb 2 (a / q) ≤ α * κ / k := by
    apply (le_div_iff₀ hkr).2
    have hlognonneg : 0 ≤ Real.logb 2 (a / q) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hkceil hlognonneg
    have hακ := le_mul_of_one_le_left hκ hα
    linarith [show 3 * Real.logb 2 (a / q) * k =
      3 * ((k : ℝ) * Real.logb 2 (a / q)) by ring,
      show 6 * a * Real.logb 2 (a / q) =
      3 * ((2 * a) * Real.logb 2 (a / q)) by ring]
  have hmoment (j : Fin k) :
      (∑ f : Fin N → Fin k, (2 : ℝ) ^ partCount f Y j) / (k : ℝ) ^ N ≤
        (2 : ℝ) ^ ((3 / 2 : ℝ) * (α * κ / k)) := by
    refine (partitionMoment hk Y j).trans (Real.rpow_le_rpow_of_exponent_le h2.le ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY hkr.le) (by norm_num)
  exact partitionBound hk q _ _ Y hmoment hqk (by linarith)

private theorem dPrime_bounds {d : ℕ} (hd : 1 ≤ d) (κ : Fin d → ℚ) (q : ℚ) :
    1 ≤ dPrime κ q ∧ dPrime κ q ≤ d := by
  classical
  unfold dPrime
  split
  · rename_i h
    obtain ⟨hlo, hhi, _⟩ := Nat.find_spec h
    exact ⟨hlo, by omega⟩
  · exact ⟨hd, le_rfl⟩

private theorem dPrime_gap {d : ℕ} (κ : Fin d → ℚ) (q : ℚ) (h : dPrime κ q < d) :
    DPrimeCond κ q (dPrime κ q) := by
  classical
  unfold dPrime
  split
  · rename_i hfind
    exact (Nat.find_spec hfind).2.2
  · rename_i hnone
    have heq : dPrime κ q = d := by simp [dPrime, hnone]
    omega

private theorem assignedCount_le {d ℓ : ℕ} (J : List ℕ) (κ : Fin d → ℚ)
    (σ : Fin J.length → Option (Fin d)) (hJ : JobsInRange ℓ J)
    (hbox : partialProfile (jobsOf J) σ ∈ partialBox ℓ κ) (i : Fin d) :
    (((Finset.univ.filter fun j => σ j = some i).card : ℕ) : ℝ) <
      ((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) := by
  classical
  let assigned : Finset (Fin J.length) := Finset.univ.filter fun j => σ j = some i
  have hw (j : Fin J.length) : (2 : ℝ) ^ ℓ ≤ jobsOf J j := by
    change (2 : ℝ) ^ ℓ ≤ (J.get j : ℝ)
    exact_mod_cast (hJ _ (List.get_mem J j)).1
  apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ 2 ^ ℓ)
  calc
    (assigned.card : ℝ) * (2 : ℝ) ^ ℓ = ∑ _j ∈ assigned, (2 : ℝ) ^ ℓ := by
      simp [nsmul_eq_mul]
    _ ≤ partialProfile (jobsOf J) σ i :=
      Finset.sum_le_sum fun j _ => hw j
    _ < _ := by
      have hu := (hbox i).2
      change partialProfile (jobsOf J) σ i <
        (2 * (d : ℝ) + 1) * (κ i : ℝ) / (2 * d * epsOf ℓ) at hu
      simpa [epsOf, div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using hu

/- Birthday bound adapted from the checked workspace proof of Lemma 4.1. -/
private theorem collisionCard {N K : ℕ} (x y : Fin N) (hxy : x ≠ y) :
    (Finset.univ.filter (fun f : Fin N → Fin K => f x = f y)).card * K = K ^ N := by
  classical
  let E := {f : Fin N → Fin K // f x = f y}
  let e : (Fin N → Fin K) ≃ E × Fin K :=
    { toFun := fun f => (⟨Function.update f x (f y), by simp [Function.update, hxy.symm]⟩, f x)
      invFun := fun p => Function.update p.1.val x p.2
      left_inv := by
        intro f
        ext i
        by_cases hi : i = x <;> simp [Function.update, hi]
      right_inv := by
        rintro ⟨⟨f, hf⟩, a⟩
        apply Prod.ext
        · apply Subtype.ext
          ext i
          by_cases hi : i = x
          · subst i
            simpa [Function.update, hxy.symm] using congrArg Fin.val hf.symm
          · simp [Function.update, hi]
        · simp }
  simpa [E, Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun] using (Fintype.card_congr e).symm

private theorem separated_partition_probability (N K : ℕ) (hK : 0 < K)
    (Y : Finset (Fin N)) (hY : Y.card ^ 2 ≤ K) :
    (1 / 4 : ℝ) ≤ partitionProb N K (fun f => ∀ i, partCount f Y i ≤ 1) := by
  classical
  let pairs := (Y ×ˢ Y).filter (fun p => p.1 < p.2)
  let flipPairs := pairs.image Prod.swap
  have hdis : Disjoint pairs flipPairs := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact (lt_asymm (Finset.mem_filter.mp hq).2) (Finset.mem_filter.mp hp).2
  have hpair : 2 * pairs.card ≤ Y.card ^ 2 := by
    have hsub : pairs ∪ flipPairs ⊆ Y ×ˢ Y := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).1
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have h := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_product.mpr ⟨h.2, h.1⟩
    have hh := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.card_product] at hh
    simpa [flipPairs, Finset.card_image_of_injective _ Prod.swap_injective, two_mul, pow_two] using hh
  have hpairK : 2 * pairs.card ≤ K := hpair.trans hY
  let good (f : Fin N → Fin K) := ∀ i, partCount f Y i ≤ 1
  let bad := Finset.univ.filter (fun f => ¬ good f)
  let coll (p : Fin N × Fin N) := Finset.univ.filter (fun f : Fin N → Fin K => f p.1 = f p.2)
  have hbadsub : bad ⊆ pairs.biUnion coll := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    change ¬ (∀ i, partCount f Y i ≤ 1) at hf'
    push Not at hf'
    obtain ⟨i, hi⟩ := hf'
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (Y.filter (fun x => f x = i)).card from hi)
    obtain ⟨hxY, hxC⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyY, hyC⟩ := Finset.mem_filter.mp hy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxY, hyY⟩, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC.trans hyC.symm⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyY, hxY⟩, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC.trans hxC.symm⟩⟩
  have hbad : bad.card * K ≤ pairs.card * K ^ N := by
    calc
      _ ≤ (∑ p ∈ pairs, (coll p).card) * K :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hbadsub).trans Finset.card_biUnion_le)
      _ = ∑ p ∈ pairs, (coll p).card * K := Finset.sum_mul ..
      _ = _ := by
        rw [Finset.sum_congr rfl (fun p hp => collisionCard p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))]
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
  have hb2 : 2 * bad.card ≤ K ^ N := by
    apply Nat.le_of_mul_le_mul_right (c := K)
    · calc
        (2 * bad.card) * K = 2 * (bad.card * K) := by ac_rfl
        _ ≤ 2 * (pairs.card * K ^ N) := Nat.mul_le_mul_left _ hbad
        _ = (2 * pairs.card) * K ^ N := by ac_rfl
        _ ≤ K * K ^ N := Nat.mul_le_mul_right _ hpairK
        _ = _ := Nat.mul_comm ..
    · exact hK
  have htotal : (Finset.univ.filter good).card + bad.card = K ^ N := by
    simpa [bad, Fintype.card_fun] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N → Fin K))) good)
  have htotalR : ((Finset.univ.filter good).card : ℝ) + bad.card = (K : ℝ) ^ N := by exact_mod_cast htotal
  have hb2R : 2 * (bad.card : ℝ) ≤ (K : ℝ) ^ N := by exact_mod_cast hb2
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hprob : (1 / 4 : ℝ) ≤ ((Finset.univ.filter good).card : ℝ) / (K : ℝ) ^ N := by
    apply (le_div_iff₀ (pow_pos hKR N)).2
    linarith [pow_pos hKR N]
  have hf := Finset.filter_congr_decidable Finset.univ good (Classical.decPred good)
  unfold partitionProb
  have h := congrArg (fun s : Finset (Fin N → Fin K) => (s.card : ℝ) / (K : ℝ) ^ N) hf
  exact le_trans hprob (le_of_eq h.symm)

private theorem probability_all_draws {α β : Type} (p : PMF β) (E : Set β)
    (indices : List α) :
    (indices.mapM fun _ => p).toOuterMeasure {xs | ∀ x ∈ xs, x ∈ E} =
      p.toOuterMeasure E ^ indices.length := by
  classical
  induction indices with
  | nil =>
    rw [List.mapM_nil]
    change (PMF.pure ([] : List β)).toOuterMeasure _ = _
    simp [PMF.toOuterMeasure_pure_apply]
  | cons i indices ih =>
    rw [List.mapM_cons]
    change (p.bind fun x => (indices.mapM fun _ => p).map (List.cons x)).toOuterMeasure _ = _
    rw [PMF.toOuterMeasure_bind_apply]
    calc
      _ = ∑' x, E.indicator p x *
          (indices.mapM fun _ => p).toOuterMeasure {xs | ∀ y ∈ xs, y ∈ E} := by
        apply tsum_congr
        intro x
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]
          congr 2
          ext xs
          simp [hx]
        · have hpre : List.cons x ⁻¹' {xs | ∀ y ∈ xs, y ∈ E} = ∅ := by
            ext xs
            simp [hx]
          simp [hpre, hx]
      _ = _ := by
        rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, ih, List.length_cons, pow_succ']

private theorem numK_scale_bounds {d ℓ a : ℕ} (hd : 1 ≤ d)
    (κ : Fin d → ℚ) (q : ℚ) (hκ : KappaAdmissible a ℓ κ) :
    let scale : ℝ := (2 * (d : ℝ) + 1) * (kap κ (dPrime κ q) : ℝ) / (2 * d)
    1 ≤ scale ∧ scale ≤ (numK κ q : ℝ) ∧ (numK κ q : ℝ) ≤ 2 * scale := by
  have hp := dPrime_bounds hd κ q
  have hkap : 1 ≤ kap κ (dPrime κ q) := by
    rw [kap, dif_pos ⟨by omega, hp.1⟩]
    exact (hκ.2 _).1
  have hdQ : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  let scale : ℚ := (2 * (d : ℚ) + 1) * kap κ (dPrime κ q) / (2 * d)
  have hs : 1 ≤ scale := by
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2 * d)).2
    have hmul := mul_le_mul_of_nonneg_left hkap (by positivity : 0 ≤ (2 * (d : ℚ) + 1))
    linarith
  have hlo : scale ≤ (numK κ q : ℚ) := Nat.le_ceil scale
  have hhi : (numK κ q : ℚ) < scale + 1 := Nat.ceil_lt_add_one (by linarith)
  have hhi' : (numK κ q : ℚ) ≤ 2 * scale := by linarith
  have hcast : (scale : ℝ) =
      (2 * (d : ℝ) + 1) * (kap κ (dPrime κ q) : ℝ) / (2 * d) := by
    simp [scale, Rat.cast_div, Rat.cast_mul, Rat.cast_add]
  change 1 ≤ _ ∧ _ ≤ _ ∧ _ ≤ _
  rw [← hcast]
  exact ⟨by exact_mod_cast hs, by exact_mod_cast hlo, by exact_mod_cast hhi'⟩

private theorem numR_failure_bound {d : ℕ} (κ : Fin d → ℚ) (q : ℚ)
    (hK : 0 < numK κ q) (hq : 0 < q) :
    (3 / 4 : ℝ) ^ numR κ q ≤ (q : ℝ) / (3 * (numK κ q : ℝ)) := by
  have hKreal : (0 : ℝ) < numK κ q := by exact_mod_cast hK
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let x : ℝ := 3 * (numK κ q : ℝ) / (q : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hceil : Real.logb (4 / 3) x ≤ (numR κ q : ℝ) := Nat.le_ceil _
  have hpow : x ≤ (4 / 3 : ℝ) ^ numR κ q := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num) hx,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  have hinv := (inv_le_inv₀
    (show (0 : ℝ) < (4 / 3 : ℝ) ^ numR κ q by positivity) hx).2 hpow
  have hreciprocal : (4 / 3 : ℝ)⁻¹ = 3 / 4 := by norm_num
  simpa only [x, inv_div, ← inv_pow, hreciprocal] using hinv

private theorem square_le_numG {d : ℕ} (κ : Fin d → ℚ) (q : ℚ) :
    ⌈gammaPar κ q⌉₊ ^ 2 ≤ numG κ q :=
  Nat.le_pow_clog (by decide) _

private theorem outcome_measure_le_one {α : Type} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≤ 1 := by
  calc
    p.toOuterMeasure E ≤ p.toOuterMeasure Set.univ :=
      p.toOuterMeasure.mono (Set.subset_univ E)
    _ = 1 := (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)

private theorem outcome_measure_add_complement {α : Type} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  calc
    _ = ∑' a, p a := by
      apply tsum_congr
      intro a
      by_cases ha : a ∈ E <;> simp [ha]
    _ = 1 := p.tsum_coe

private theorem outcome_measure_complement_le_of_success {α : Type} (p : PMF α) (E : Set α)
    (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : ENNReal.ofReal (1 - q) ≤ p.toOuterMeasure E) :
    p.toOuterMeasure Eᶜ ≤ ENNReal.ofReal q := by
  have hs := outcome_measure_add_complement p E
  have hc : ENNReal.ofReal (1 - q) + ENNReal.ofReal q = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq₁) hq₀]
    simp
  have hle : ENNReal.ofReal (1 - q) + p.toOuterMeasure Eᶜ ≤
      ENNReal.ofReal (1 - q) + ENNReal.ofReal q := by
    rw [hc, ← hs]
    exact add_le_add h le_rfl
  exact (ENNReal.add_le_add_iff_left (by simp)).mp hle

private theorem outcome_measure_success_of_complement_le {α : Type} (p : PMF α) (E : Set α)
    (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : p.toOuterMeasure Eᶜ ≤ ENNReal.ofReal q) :
    ENNReal.ofReal (1 - q) ≤ p.toOuterMeasure E := by
  have hs := outcome_measure_add_complement p E
  have hc : ENNReal.ofReal (1 - q) + ENNReal.ofReal q = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq₁) hq₀]
    simp
  have hle : ENNReal.ofReal (1 - q) + ENNReal.ofReal q ≤
      p.toOuterMeasure E + ENNReal.ofReal q := by
    rw [hc, ← hs]
    exact add_le_add le_rfl h
  exact (ENNReal.add_le_add_iff_right (by simp)).mp hle

private theorem bound_bad_outputs_of_bind {α β : Type} (p : PMF α) (next : α → PMF β)
    (badInput : Set α) (badOutput : Set β) (a b : ℝ≥0∞)
    (ha : p.toOuterMeasure badInput ≤ a)
    (hb : ∀ x ∉ badInput, (next x).toOuterMeasure badOutput ≤ b) :
    (p.bind next).toOuterMeasure badOutput ≤ a + b := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ (∑' x, (badInput.indicator (fun y => p y) x + p x * b)) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ badInput
      · rw [Set.indicator_of_mem hx]
        calc
          _ ≤ p x * 1 := mul_le_mul_of_nonneg_left (outcome_measure_le_one (next x) badOutput) (by positivity)
          _ ≤ _ := by simp
      · rw [Set.indicator_of_notMem hx, zero_add]
        exact mul_le_mul_of_nonneg_left (hb x hx) (by positivity)
    _ = p.toOuterMeasure badInput + b := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
        PMF.toOuterMeasure_apply]
    _ ≤ _ := add_le_add ha le_rfl

private theorem kap_at_index {d : ℕ} (κ : Fin d → ℚ) (i : Fin d) :
    kap κ (i.val + 1) = κ i := by
  simp [kap, i.isLt]

private theorem first_coordinate_concentration {N d ℓ a : ℕ} (hd : 1 ≤ d)
    (κ : Fin d → ℚ) (q : ℚ) (hκ : KappaAdmissible a ℓ κ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (Y : Finset (Fin N)) (i : Fin d)
    (hY : (Y.card : ℝ) ≤ ((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ)) :
    let K := numK κ q
    let qFine : ℝ := (q : ℝ) / (3 * d)
    let threshold : ℝ := if i.val < dPrime κ q then 6 * Real.logb 2 ((K : ℝ) / qFine)
      else 2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / K)
    ENNReal.ofReal (1 - qFine) ≤ (randomPartition N K).toOuterMeasure
      {f | ∀ lv < K, ((Y.filter fun j => f j = lv).card : ℝ) ≤ threshold} := by
  classical
  let K := numK κ q
  let qFine : ℝ := (q : ℝ) / (3 * d)
  let ratio : ℝ := (2 * (d : ℝ) + 1) / (2 * d)
  let scale : ℝ := ratio * (kap κ (dPrime κ q) : ℝ)
  let threshold : ℝ := if i.val < dPrime κ q then
    6 * Real.logb 2 ((K : ℝ) / qFine) else 2 * (ratio * (κ i : ℝ) / K)
  change ENNReal.ofReal (1 - qFine) ≤ (randomPartition N K).toOuterMeasure
    {f | ∀ lv < K, ((Y.filter fun j => f j = lv).card : ℝ) ≤ threshold}
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqR₀ : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hqR₁ : (q : ℝ) < 1 := by exact_mod_cast hq₁
  have hqFine₀ : 0 < qFine := by dsimp [qFine]; positivity
  have hqFine_le : qFine ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * d)).2
    linarith
  have hratio : 1 ≤ ratio := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).2
    linarith
  have hscaleEq : scale = (2 * (d : ℝ) + 1) * (kap κ (dPrime κ q) : ℝ) / (2 * d) := by
    dsimp [scale, ratio]
    ring
  have hscale : 1 ≤ scale ∧ scale ≤ (K : ℝ) ∧ (K : ℝ) ≤ 2 * scale := by
    rw [hscaleEq]
    exact numK_scale_bounds hd κ q hκ
  have hKR : (1 : ℝ) ≤ K := hscale.1.trans hscale.2.1
  have hKR₀ : (0 : ℝ) < K := by linarith
  have hK : 0 < K := by exact_mod_cast hKR₀
  have hqk : 0 < (K : ℝ) / qFine := div_pos hKR₀ hqFine₀
  rw [random_partition_event_mass N K hK]
  apply ENNReal.ofReal_le_ofReal
  have hE :
      (fun f : Fin N → Fin K => ∀ lv < K,
        ((Y.filter fun j => (f j).val = lv).card : ℝ) ≤ threshold) =
      (fun f : Fin N → Fin K => ∀ j, (partCount f Y j : ℝ) ≤ threshold) := by
    funext f
    apply propext
    have hCount (j : Fin K) :
        (Y.filter fun z => (f z).val = j.val).card = partCount f Y j := by
      simp [partCount, Fin.ext_iff]
    constructor
    · intro h j
      simpa only [hCount j] using h j.val j.isLt
    · intro h lv hl
      simpa only [hCount ⟨lv, hl⟩] using h ⟨lv, hl⟩
  change 1 - qFine ≤ partitionProb N K
    (fun f : Fin N → Fin K => ∀ lv < K,
      ((Y.filter fun j => (f j).val = lv).card : ℝ) ≤ threshold)
  rw [hE]
  have hp := dPrime_bounds hd κ q
  have hpidx : dPrime κ q - 1 < d := by omega
  let index : Fin d := ⟨dPrime κ q - 1, hpidx⟩
  have hkap : kap κ (dPrime κ q) = κ index := by
    rw [kap, dif_pos ⟨hpidx, hp.1⟩]
  by_cases hi : i.val < dPrime κ q
  · have hiindex : i ≤ index := by
      change i.val ≤ dPrime κ q - 1
      omega
    have hκi : (κ i : ℝ) ≤ (κ index : ℝ) := by exact_mod_cast hκ.1 hiindex
    have hbound : (Y.card : ℝ) ≤ K := by
      calc
        _ ≤ ratio * (κ i : ℝ) := hY
        _ ≤ ratio * (κ index : ℝ) := mul_le_mul_of_nonneg_left hκi (by linarith)
        _ = scale := by simp [scale, hkap]
        _ ≤ _ := hscale.2.1
    have hm : (Y.card : ℝ) / K ≤ 1 := (div_le_iff₀ hKR₀).2 (by simpa using hbound)
    have hlog : 1 ≤ Real.logb 2 ((K : ℝ) / qFine) := by
      have htwo : (2 : ℝ) ≤ (K : ℝ) / qFine := (le_div_iff₀ hqFine₀).2 (by linarith)
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) htwo
    have hmoment (j : Fin K) :
        (∑ f : Fin N → Fin K, (2 : ℝ) ^ partCount f Y j) / (K : ℝ) ^ N ≤
          (2 : ℝ) ^ (3 / 2 : ℝ) := by
      refine (partitionMoment hK Y j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      rw [mul_div_assoc]
      linarith
    dsimp only [threshold]
    rw [if_pos hi]
    exact partitionBound hK qFine _ _ Y hmoment hqk (by linarith)
  · have hpi : dPrime κ q ≤ i.val := Nat.le_of_not_gt hi
    have hpd : dPrime κ q < d := lt_of_le_of_lt hpi i.isLt
    have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hqFine_small : qFine ≤ 1 / 6 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * d)).2
      linarith
    have hbase : 4 ≤ scale / qFine := (le_div_iff₀ hqFine₀).2 (by linarith [hscale.1])
    let nextIndex : Fin d := ⟨dPrime κ q, hpd⟩
    have hni : nextIndex ≤ i := hpi
    have hκnext : (κ nextIndex : ℝ) ≤ (κ i : ℝ) := by exact_mod_cast hκ.1 hni
    have hgapRaw := dPrime_gap κ q hpd
    unfold DPrimeCond at hgapRaw
    have hlogEq : 3 * (d : ℝ) / (q : ℝ) * ratio * (kap κ (dPrime κ q) : ℝ) =
        scale / qFine := by
      dsimp [scale, qFine]
      field_simp
    change 6 * ratio * (kap κ (dPrime κ q) : ℝ) *
      Real.logb 2 (3 * (d : ℝ) / (q : ℝ) * ratio * (kap κ (dPrime κ q) : ℝ)) <
      (kap κ (dPrime κ q + 1) : ℝ) at hgapRaw
    have hkapnext : kap κ (dPrime κ q + 1) = κ nextIndex := kap_at_index κ nextIndex
    rw [hlogEq, hkapnext] at hgapRaw
    have hgap : 6 * scale * Real.logb 2 (scale / qFine) ≤ (κ i : ℝ) := by
      have heq : 6 * scale = 6 * ratio * (kap κ (dPrime κ q) : ℝ) := by dsimp [scale]; ring
      rw [heq]
      exact hgapRaw.le.trans hκnext
    have hκi₀ : (0 : ℝ) ≤ κ i := by exact_mod_cast (show 0 ≤ κ i from by linarith [(hκ.2 i).1])
    dsimp only [threshold]
    rw [if_neg hi]
    exact partition_count_of_ceiling_gap hK Y qFine scale ratio (κ i : ℝ) hqFine₀
      hbase hratio hscale.2.2 hκi₀ hgap hY

private theorem finite_union_failure_bound {α ι : Type} [Fintype ι]
    (p : PMF α) (bad : ι → Set α) (bound : ι → ℝ≥0∞)
    (h : ∀ i, p.toOuterMeasure (bad i) ≤ bound i) :
    p.toOuterMeasure (⋃ i, bad i) ≤ ∑ i, bound i := by
  calc
    _ ≤ ∑' i, p.toOuterMeasure (bad i) := MeasureTheory.measure_iUnion_le bad
    _ ≤ ∑' i, bound i := ENNReal.tsum_le_tsum h
    _ = _ := tsum_fintype _

private theorem first_layer_concentration {d ℓ a : ℕ} (hd : 1 ≤ d)
    (J : List ℕ) (κ : Fin d → ℚ) (q : ℚ)
    (hJ : JobsInRange ℓ J) (hκ : KappaAdmissible a ℓ κ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (σ : Fin J.length → Option (Fin d))
    (hbox : partialProfile (jobsOf J) σ ∈ partialBox ℓ κ) :
    let K := numK κ q
    let qFine : ℝ := (q : ℝ) / (3 * d)
    ENNReal.ofReal (1 - (q : ℝ) / 3) ≤ (randomPartition J.length K).toOuterMeasure
      {f | ∀ (i : Fin d) (lv : ℕ), lv < K →
        (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
        if i.val < dPrime κ q then 6 * Real.logb 2 ((K : ℝ) / qFine)
          else 2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / K)} := by
  classical
  let K := numK κ q
  let qFine : ℝ := (q : ℝ) / (3 * d)
  let p := randomPartition J.length K
  let good (i : Fin d) : Set (Fin J.length → ℕ) :=
    {f | ∀ lv < K,
      (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
      if i.val < dPrime κ q then 6 * Real.logb 2 ((K : ℝ) / qFine)
        else 2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / K)}
  let allGood : Set (Fin J.length → ℕ) := {f | ∀ i, f ∈ good i}
  change ENNReal.ofReal (1 - (q : ℝ) / 3) ≤ p.toOuterMeasure allGood
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq₀R : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hq₁R : (q : ℝ) < 1 := by exact_mod_cast hq₁
  have hqFine₀ : 0 ≤ qFine := by dsimp [qFine]; positivity
  have hqFine₁ : qFine ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * d)).2
    linarith
  have hlocal (i : Fin d) : p.toOuterMeasure (good i)ᶜ ≤ ENNReal.ofReal qFine := by
    apply outcome_measure_complement_le_of_success p (good i) qFine hqFine₀ hqFine₁
    exact first_coordinate_concentration hd κ q hκ hq₀ hq₁
      (Finset.univ.filter fun j => σ j = some i) i (assignedCount_le J κ σ hJ hbox i).le
  apply outcome_measure_success_of_complement_le p allGood ((q : ℝ) / 3) (by positivity) (by linarith)
  have hbad : allGoodᶜ = ⋃ i, (good i)ᶜ := by
    ext f
    simp [allGood, not_forall]
  rw [hbad]
  calc
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal qFine :=
      finite_union_failure_bound p (fun i => (good i)ᶜ) (fun _ => ENNReal.ofReal qFine) hlocal
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      congr 1
      dsimp [qFine]
      field_simp

private def earlyOccurrences {N d : ℕ} (σ : Fin N → Option (Fin d))
    (f : Fin N → ℕ) (lv cut : ℕ) : Finset (Fin N) :=
  (Finset.univ.filter fun i : Fin d => i.val < cut).biUnion fun i =>
    (Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv

private theorem early_occurrences_card_le {N d : ℕ} (σ : Fin N → Option (Fin d))
    (f : Fin N → ℕ) (lv cut : ℕ) (bound : ℝ) (hbound : 0 ≤ bound)
    (h : ∀ i : Fin d, i.val < cut →
      (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤ bound) :
    ((earlyOccurrences σ f lv cut).card : ℝ) ≤ (d : ℝ) * bound := by
  let early := Finset.univ.filter fun i : Fin d => i.val < cut
  let jobs (i : Fin d) := (Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv
  have hcount : (early.biUnion jobs).card ≤ ∑ i ∈ early, (jobs i).card := Finset.card_biUnion_le
  have hd : (early.card : ℝ) ≤ d := by
    exact_mod_cast (le_trans (Finset.card_le_univ early) (by simp : Fintype.card (Fin d) ≤ d))
  calc
    ((earlyOccurrences σ f lv cut).card : ℝ) ≤ ∑ i ∈ early, ((jobs i).card : ℝ) := by
      exact_mod_cast hcount
    _ ≤ ∑ _i ∈ early, bound := Finset.sum_le_sum fun i hi => h i (Finset.mem_filter.mp hi).2
    _ = (early.card : ℝ) * bound := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd hbound

private theorem single_draw_separates {N G : ℕ} (hG : 0 < G) (Y : Finset (Fin N))
    (hcard : Y.card ^ 2 ≤ G) :
    ENNReal.ofReal (1 / 4 : ℝ) ≤ (randomPartition N G).toOuterMeasure
      {g | ∀ j : Fin G, (Y.filter fun z => g z = j.val).card ≤ 1} := by
  classical
  rw [random_partition_event_mass N G hG]
  apply ENNReal.ofReal_le_ofReal
  have hE :
      (fun f : Fin N → Fin G => ∀ j : Fin G,
        (Y.filter fun z => (f z).val = j.val).card ≤ 1) =
      (fun f : Fin N → Fin G => ∀ j, partCount f Y j ≤ 1) := by
    funext f
    simp [partCount, Fin.ext_iff]
  change (1 / 4 : ℝ) ≤ partitionProb N G
    (fun f : Fin N → Fin G => ∀ j : Fin G, (Y.filter fun z => (f z).val = j.val).card ≤ 1)
  rw [hE]
  exact separated_partition_probability N G hG Y hcard

private theorem no_draw_failure_le {α β : Type} (indices : List α) (p : PMF β)
    (E : Set β) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : ENNReal.ofReal (1 - q) ≤ p.toOuterMeasure E) :
    (indices.mapM fun _ => p).toOuterMeasure {draws | ∀ x ∈ draws, x ∉ E} ≤
      ENNReal.ofReal (q ^ indices.length) := by
  change (indices.mapM fun _ => p).toOuterMeasure {draws | ∀ x ∈ draws, x ∈ Eᶜ} ≤ _
  rw [probability_all_draws p Eᶜ indices, ENNReal.ofReal_pow hq₀]
  exact pow_le_pow_left' (outcome_measure_complement_le_of_success p E q hq₀ hq₁ h) _

private theorem second_partitions_concentration {N K G R : ℕ}
    (hK : 0 < K) (hG : 0 < G) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (Y : Fin K → Finset (Fin N)) (hspace : ∀ lv, (Y lv).card ^ 2 ≤ G)
    (hqR : (3 / 4 : ℝ) ^ R ≤ q / (3 * K)) :
    ENNReal.ofReal (1 - q / 3) ≤
      ((List.range R).mapM fun _ => randomPartition N G).toOuterMeasure
        {gs | ∀ lv : Fin K, ∃ g ∈ gs,
          ∀ j : Fin G, ((Y lv).filter fun z => g z = j.val).card ≤ 1} := by
  classical
  let p := randomPartition N G
  let draws := (List.range R).mapM fun _ => p
  let separates (lv : Fin K) : Set (Fin N → ℕ) :=
    {g | ∀ j : Fin G, ((Y lv).filter fun z => g z = j.val).card ≤ 1}
  let good : Set (List (Fin N → ℕ)) := {gs | ∀ lv : Fin K, ∃ g ∈ gs, g ∈ separates lv}
  let bad (lv : Fin K) : Set (List (Fin N → ℕ)) := {gs | ∀ g ∈ gs, g ∉ separates lv}
  change ENNReal.ofReal (1 - q / 3) ≤ draws.toOuterMeasure good
  apply outcome_measure_success_of_complement_le draws good (q / 3) (by positivity) (by linarith)
  have hcomp : goodᶜ = ⋃ lv, bad lv := by
    ext gs
    simp [good, bad, not_forall, not_and]
  rw [hcomp]
  have hlocal (lv : Fin K) : draws.toOuterMeasure (bad lv) ≤ ENNReal.ofReal (q / (3 * K)) := by
    have hsuccess : ENNReal.ofReal (1 - (3 / 4 : ℝ)) ≤ p.toOuterMeasure (separates lv) := by
      norm_num
      exact single_draw_separates hG (Y lv) (hspace lv)
    calc
      _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ R) := by
        simpa [draws, bad] using no_draw_failure_le (List.range R) p (separates lv)
          (3 / 4 : ℝ) (by norm_num) (by norm_num) hsuccess
      _ ≤ _ := ENNReal.ofReal_le_ofReal hqR
  calc
    _ ≤ ∑ _lv : Fin K, ENNReal.ofReal (q / (3 * K)) :=
      finite_union_failure_bound draws bad (fun _ => ENNReal.ofReal (q / (3 * K))) hlocal
    _ = ENNReal.ofReal (q / 3) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      congr 1
      have hkR : (0 : ℝ) < K := by exact_mod_cast hK
      field_simp

private theorem second_layer_given_first {d N : ℕ}
    (hd : 1 ≤ d) (κ : Fin d → ℚ) (q : ℚ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hK : 0 < numK κ q) (σ : Fin N → Option (Fin d)) (f : Fin N → ℕ)
    (hfirst : ∀ (i : Fin d) (lv : ℕ), i.val < dPrime κ q → lv < numK κ q →
      (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
        6 * Real.logb 2 (3 * d * (numK κ q : ℝ) / (q : ℝ))) :
    ENNReal.ofReal (1 - (q : ℝ) / 3) ≤
      ((List.range (numR κ q)).mapM fun _ => randomPartition N (numG κ q)).toOuterMeasure
        {gs | ∀ lv : Fin (numK κ q), ∃ g ∈ gs,
          ∀ j : Fin (numG κ q),
            ((earlyOccurrences σ f lv.val (dPrime κ q)).filter fun z => g z = j.val).card ≤ 1} := by
  let K := numK κ q
  let G := numG κ q
  let R := numR κ q
  let bound : ℝ := 6 * Real.logb 2 (3 * d * (K : ℝ) / (q : ℝ))
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hqR₀ : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hqR₁ : (q : ℝ) < 1 := by exact_mod_cast hq₁
  have hdom : (1 : ℝ) ≤ 3 * d * K / (q : ℝ) := by
    apply (le_div_iff₀ hqR₀).2
    calc
      1 * (q : ℝ) ≤ 3 * d := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hKR
  have hbound : 0 ≤ bound := by
    exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hdom)
  have hG : 0 < G := by
    dsimp [G, numG]
    positivity
  let Y (lv : Fin K) := earlyOccurrences σ f lv.val (dPrime κ q)
  have hspace (lv : Fin K) : (Y lv).card ^ 2 ≤ G := by
    have hcard : ((Y lv).card : ℝ) ≤ (d : ℝ) * bound :=
      early_occurrences_card_le σ f lv.val _ bound hbound (fun i hi => hfirst i lv.val hi lv.isLt)
    have hγ : (d : ℝ) * bound = gammaPar κ q := by
      dsimp [bound, gammaPar, K]
      ring
    have hceil : (Y lv).card ≤ ⌈gammaPar κ q⌉₊ := by
      rw [hγ] at hcard
      exact_mod_cast hcard.trans (Nat.le_ceil (gammaPar κ q))
    exact (Nat.pow_le_pow_left hceil 2).trans (square_le_numG κ q)
  exact second_partitions_concentration hK hG (q : ℝ) hqR₀.le hqR₁.le Y hspace
    (numR_failure_bound κ q hK hq₀)

private theorem length_of_partition_draws {N G R : ℕ} {gs : List (Fin N → ℕ)}
    (h : gs ∈ ((List.range R).mapM fun _ => randomPartition N G).support) :
    gs.length = R := by
  have hne := (PMF.mem_support_iff _ _).mp h
  rw [mapM_const_apply] at hne
  by_contra hn
  simp [hn] at hne

private theorem choose_repetition_index {N R : ℕ} {gs : List (Fin N → ℕ)}
    (hlen : gs.length = R) (E : Set (Fin N → ℕ)) (h : ∃ g ∈ gs, g ∈ E) :
    ∃ r < R, gs.getD r (fun _ => 0) ∈ E := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hg
  exact ⟨r, hlen ▸ hr, by simpa only [List.getD_eq_getElem gs (fun _ => 0) hr] using he⟩

private theorem partition_labels_bounded {N K : ℕ} (hK : 0 < K) {f : Fin N → ℕ}
    (hf : f ∈ (randomPartition N K).support) : ∀ i, f i < K := by
  rw [random_partition_uniform N K hK] at hf
  obtain ⟨g, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
  exact fun i => (g i).isLt

private theorem partition_draws_supported {N G R : ℕ} {gs : List (Fin N → ℕ)}
    (h : gs ∈ ((List.range R).mapM fun _ => randomPartition N G).support)
    {g : Fin N → ℕ} (hg : g ∈ gs) : g ∈ (randomPartition N G).support := by
  have hne := (PMF.mem_support_iff _ _).mp h
  apply (PMF.mem_support_iff _ _).mpr
  intro hzero
  apply hne
  rw [mapM_const_apply, if_pos (by simpa using length_of_partition_draws h)]
  apply List.prod_eq_zero
  have hm := List.mem_map_of_mem (f := fun f => randomPartition N G f) hg
  rwa [hzero] at hm

private theorem subJobs_mem_original (J : List ℕ) (f g : Fin J.length → ℕ)
    (lv gv : ℕ) {b : ℕ} (hb : b ∈ subJobs J f g lv gv) : b ∈ J := by
  classical
  unfold subJobs at hb
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hb
  exact List.get_mem J j

private theorem subJobs_card_le_original (J : List ℕ) (f g : Fin J.length → ℕ)
    (lv gv : ℕ) : (subJobs J f g lv gv).card ≤ J.length := by
  classical
  unfold subJobs
  rw [Multiset.card_map]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem complete_profile_projects_to_leaf {d : ℕ} (ℓ C₁ c₁ : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (B : Multiset ℕ) (q₀ : ℚ)
    (T : Finset (Fin (d - dPrime κ q + 1) → ℚ))
    (z : Fin (d - dPrime κ q + 1) → ℝ)
    (hz : z ∈ workProfiles (d - dPrime κ q + 1) (jobsOf B.toList) ∩
      Set.Icc 0 (fun i => (recTargets ℓ κ q B i : ℝ)))
    (happrox : ApproxAdd (workProfiles (d - dPrime κ q + 1) (jobsOf B.toList))
      ((fun (x : Fin (d - dPrime κ q + 1) → ℚ) i => (x i : ℝ)) '' (T : Set _))
      (Set.Icc 0 (fun i => (recTargets ℓ κ q B i : ℝ)))
      (cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀)) :
    ∃ y ∈ piProj ℓ C₁ c₁ κ q B q₀ T, ∀ t, |(y t : ℝ) - z t.castSucc| ≤
      cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀ t.castSucc := by
  obtain ⟨_, _, _, _, forward, _⟩ := happrox
  obtain ⟨_, ⟨x, hx, rfl⟩, hlo, hhi⟩ := forward z hz
  apply piProj_preserves_approximation ℓ C₁ c₁ κ q B q₀ T x hx (fun i => z i.castSucc)
  · exact fun t => hz.2.2 t.castSucc
  · intro t
    have hl := hlo t.castSucc
    have hh := hhi t.castSucc
    change z t.castSucc - cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀ t.castSucc ≤
      (x t.castSucc : ℝ) at hl
    change (x t.castSucc : ℝ) ≤
      z t.castSucc + cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀ t.castSucc at hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tagged_find_of_mem {α β : Type} [DecidableEq α]
    (items : List α) (value : α → β) {i : α} (hi : i ∈ items) :
    (items.map fun j => (j, value j)).find? (fun pair => decide (pair.1 = i)) =
      some (i, value i) := by
  induction items with
  | nil => simp at hi
  | cons j rest ih =>
    by_cases h : j = i
    · subst j
      simp
    · have hrest : i ∈ rest := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simp [h, ih hrest]

private theorem mem_algorithm_triples {R K G r lv gv : ℕ}
    (hr : r < R) (hlv : lv < K) (hgv : gv < G) :
    (r, lv, gv) ∈ (List.range R).flatMap
      (fun rr => (List.range K).flatMap fun ll => (List.range G).map fun gg => (rr, ll, gg)) := by
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_range.mpr hr, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨lv, List.mem_range.mpr hlv, ?_⟩
  exact List.mem_map.mpr ⟨gv, List.mem_range.mpr hgv, rfl⟩

private theorem indexed_draw_failure_le {α β : Type}
    (indices : List α) (law : α → PMF β) (good : α → Set β)
    (bound : α → ℝ≥0∞)
    (h : ∀ i ∈ indices, (law i).toOuterMeasure (good i)ᶜ ≤ bound i) :
    (indices.mapM law).toOuterMeasure {xs | ¬ List.Forall₂ (fun a b => b ∈ good a) indices xs} ≤
      (indices.map bound).sum := by
  classical
  induction indices with
  | nil =>
    rw [List.mapM_nil]
    change (PMF.pure ([] : List β)).toOuterMeasure _ ≤ _
    simp [PMF.toOuterMeasure_pure_apply]
  | cons i rest ih =>
    rw [List.mapM_cons]
    change ((law i).bind fun x => (rest.mapM law).map (List.cons x)).toOuterMeasure
      {xs | ¬ List.Forall₂ (fun a b => b ∈ good a) (i :: rest) xs} ≤
      bound i + (rest.map bound).sum
    refine bound_bad_outputs_of_bind (law i) _ (good i)ᶜ _ _ _ (h i (by simp)) ?_
    intro x hx
    rw [Set.mem_compl_iff, not_not] at hx
    rw [PMF.toOuterMeasure_map_apply]
    have hevent : List.cons x ⁻¹' {xs | ¬ List.Forall₂ (fun a b => b ∈ good a) (i :: rest) xs} =
        {xs | ¬ List.Forall₂ (fun a b => b ∈ good a) rest xs} := by
      ext xs
      change (¬ List.Forall₂ (fun a b => b ∈ good a) (i :: rest) (x :: xs)) ↔
        ¬ List.Forall₂ (fun a b => b ∈ good a) rest xs
      constructor
      · intro hbad hgood
        exact hbad (List.Forall₂.cons hx hgood)
      · intro hbad hgood
        cases hgood with
        | cons _ htail => exact hbad htail
    rw [hevent]
    exact ih (fun a ha => h a (List.mem_cons_of_mem i ha))

private theorem recursive_call_admissible {d a ℓ : ℕ} (J : List ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (hadm : IsAdmissiblePartial a ℓ J κ q)
    (B : Multiset ℕ) (hB : B ≠ 0) (hmem : ∀ x ∈ B, x ∈ J)
    (hsize : B.card ≤ J.length) (q₀ : ℚ) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) :
    IsAdmissibleComplete (6 * a) ℓ B.toList (recTargets ℓ κ q B) q₀ := by
  obtain ⟨hd, hℓ, hJobs, hJ, _, hκ, _, _⟩ := hadm
  have hBjobs : JobsInRange ℓ B.toList :=
    fun x hx => hJobs x (hmem x (Multiset.mem_toList.mp hx))
  have hBlength : B.toList.length ≤ (6 * a) * 2 ^ ℓ := by
    rw [Multiset.length_toList]
    exact hsize.trans (hJ.trans (by
      rw [mul_assoc]
      omega))
  refine ⟨hℓ, hBjobs, hBlength, ?_, hq₀, hq₁⟩
  have hdQ : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℚ) < d := by linarith
  have hpow : (0 : ℚ) < 2 ^ ℓ := by positivity
  have hKreal : (1 : ℝ) ≤ numK κ q :=
    (numK_scale_bounds hd κ q hκ).1.trans (numK_scale_bounds hd κ q hκ).2.1
  have hKnat : 1 ≤ numK κ q := by exact_mod_cast hKreal
  have hKq : (1 : ℚ) ≤ numK κ q := by exact_mod_cast hKnat
  have hKpos : (0 : ℚ) < numK κ q := by linarith
  intro t
  by_cases hti : t.val < d - dPrime κ q
  · let i : Fin d := ⟨dPrime κ q + t.val, by omega⟩
    have hindex : dPrime κ q + 1 + t.val = i.val + 1 := by dsimp [i]; omega
    rw [recTargets, if_pos hti, uTarget, hindex, kap_at_index κ i]
    have hκ₀ : 0 < κ i := lt_of_lt_of_le (by norm_num) (hκ.2 i).1
    have hκhi := (hκ.2 i).2
    push_cast
    constructor
    · positivity
    · apply (div_le_iff₀ (mul_pos hdpos hKpos)).2
      have hcoef : 4 * (d : ℚ) + 2 ≤ 6 * d := by linarith
      have hleft : (4 * (d : ℚ) + 2) * κ i * 2 ^ ℓ ≤
          (6 * d) * ((a : ℚ) * 2 ^ ℓ) * 2 ^ ℓ := by
        gcongr
      calc
        _ ≤ _ := hleft
        _ = ((6 * (a : ℚ)) * (4 : ℚ) ^ ℓ) * d := by
          rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
          ring
        _ ≤ _ := by
          gcongr
          exact le_mul_of_one_le_right hdpos.le hKq
  · rw [recTargets, if_neg hti]
    have hsum₀ : 0 < B.sum := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hB
      rw [← Multiset.sum_toList]
      exact List.sum_pos_iff_exists_pos_nat.mpr
        ⟨x, Multiset.mem_toList.mpr hx, (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le
          (hJobs x (hmem x hx)).1⟩
    have hsumHi : B.sum ≤ 2 * a * 4 ^ ℓ := by
      have hbound (x : ℕ) (hx : x ∈ B) : x ≤ 2 ^ (ℓ + 1) :=
        (hJobs x (hmem x hx)).2.le
      calc
        B.sum ≤ B.card * 2 ^ (ℓ + 1) := by
          simpa [nsmul_eq_mul] using Multiset.sum_le_card_nsmul B (2 ^ (ℓ + 1)) hbound
        _ ≤ (a * 2 ^ ℓ) * 2 ^ (ℓ + 1) :=
          Nat.mul_le_mul_right _ (hsize.trans hJ)
        _ = 2 * a * 4 ^ ℓ := by
          rw [pow_succ, show (4 : ℕ) = 2 * 2 by decide, mul_pow]
          ring
    refine ⟨by exact_mod_cast hsum₀, ?_⟩
    exact_mod_cast (hsumHi.trans (by
      rw [mul_assoc, mul_assoc]
      omega : 2 * a * 4 ^ ℓ ≤ (6 * a) * 4 ^ ℓ))

private theorem list_perm_occurrences {α : Type} {l r : List α} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  classical
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x l r _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l).length ≃ Fin (x :: r).length :=
      (finSuccEquiv l.length).trans ((Equiv.optionCongr e).trans (finSuccEquiv r.length).symm)
    refine ⟨e', fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · simp [e']
    · simpa [e'] using he j
  | swap x y l =>
    let zero : Fin ((y :: x :: l).length) := 0
    let one : Fin ((y :: x :: l).length) := (0 : Fin (l.length + 1)).succ
    refine ⟨Equiv.swap zero one, fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i⟩
    · change (y :: x :: l).get zero = (x :: y :: l).get (Equiv.swap zero one zero)
      rw [Equiv.swap_apply_left]
      rfl
    · change (y :: x :: l).get one = (x :: y :: l).get (Equiv.swap zero one one)
      rw [Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · rfl
      · exact Fin.succ_ne_zero _
      · intro he
        have := congrArg Fin.val he
        simp [one] at this
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private theorem finset_job_occurrences {n : ℕ} (T : Finset (Fin n)) (w : Fin n → ℕ) :
    let B := T.val.map w
    ∃ e : Fin B.toList.length ≃ T, ∀ j, B.toList.get j = w (e j).val := by
  classical
  let B := T.val.map w
  let source := T.toList.map w
  change ∃ e : Fin B.toList.length ≃ T, ∀ j, B.toList.get j = w (e j).val
  have hp : B.toList.Perm source := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_toList]
    dsimp [B, source]
    rw [← Multiset.map_coe, Finset.coe_toList]
  obtain ⟨e, he⟩ := list_perm_occurrences hp
  let ident : {i // i ∈ T.toList} ≃ T :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_toList)
  let lift := (finCongr (List.length_map (f := w) (as := T.toList))).trans
    ((List.Nodup.getEquiv T.toList T.nodup_toList).trans ident)
  refine ⟨e.trans lift, fun j => (he j).trans ?_⟩
  simp [source, lift, ident, List.get_eq_getElem]

private theorem work_profile_on_occurrences {n k : ℕ} (T : Finset (Fin n))
    (w : Fin n → ℕ) (σ : Fin n → Fin k) :
    let B := T.val.map w
    (fun i : Fin k => ∑ j ∈ T.filter (fun j => σ j = i), (w j : ℝ)) ∈
      workProfiles k (jobsOf B.toList) := by
  classical
  intro B
  obtain ⟨e, he⟩ := finset_job_occurrences T w
  refine ⟨fun j => σ (e j).val, ?_⟩
  funext i
  rw [workProfile, Finset.sum_filter]
  change (∑ j, if σ (e j).val = i then (B.toList.get j : ℝ) else 0) = _
  calc
    _ = ∑ j : Fin B.toList.length, if σ (e j).val = i then (w (e j).val : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [he j]
    _ = ∑ j : T, if σ j.val = i then (w j.val : ℝ) else 0 :=
      Equiv.sum_comp e (fun j : T => if σ j.val = i then (w j.val : ℝ) else 0)
    _ = _ := by
      rw [Finset.sum_filter]
      exact Finset.sum_attach T (fun j : Fin n => if σ j = i then (w j : ℝ) else 0)

private theorem mapped_erase_occurrence {n : ℕ} (T : Finset (Fin n)) (w : Fin n → ℕ)
    {j : Fin n} (hj : j ∈ T) :
    (T.erase j).val.map w = (T.val.map w).erase (w j) := by
  rw [Finset.erase_val]
  exact Multiset.map_erase_of_mem w T.val hj

private def bucketProfile {d n : ℕ} (T : Finset (Fin n))
    (w : Fin n → ℕ) (σ : Fin n → Option (Fin d)) (i : Fin d) : ℝ :=
  ∑ j ∈ T.filter (fun j => σ j = some i), (w j : ℝ)

private def tailSchedule {n d : ℕ} (cut : ℕ) (σ : Fin n → Option (Fin d))
    (j : Fin n) : Fin (d - cut + 1) :=
  match σ j with
  | none => Fin.last (d - cut)
  | some i => if h : cut ≤ i.val then
      (⟨i.val - cut, by have := i.isLt; omega⟩ : Fin (d - cut)).castSucc
    else Fin.last (d - cut)

private theorem tailSchedule_castSucc_iff {n d : ℕ} (cut : ℕ)
    (σ : Fin n → Option (Fin d)) (j : Fin n) (t : Fin (d - cut)) (i : Fin d)
    (hi : i.val = cut + t.val) :
    tailSchedule cut σ j = t.castSucc ↔ σ j = some i := by
  have hlast : Fin.last (d - cut) ≠ t.castSucc := by
    intro hh
    have he := congrArg Fin.val hh
    have ht := t.isLt
    simp at he
    omega
  unfold tailSchedule
  cases hσ : σ j with
  | none => simp [hlast]
  | some u =>
    simp only [Option.some.injEq]
    by_cases hu : cut ≤ u.val
    · rw [dif_pos hu]
      constructor
      · intro hh
        have he := congrArg Fin.val hh
        apply Fin.ext
        simp at he
        omega
      · rintro rfl
        apply Fin.ext
        simp
        omega
    · rw [dif_neg hu]
      exact iff_of_false hlast (fun h => hu (by rw [h, hi]; omega))

private theorem bucket_tail_is_feasible {d n : ℕ} (ℓ : ℕ) (κ : Fin d → ℚ) (q : ℚ)
    (hcut : dPrime κ q ≤ d) (w : Fin n → ℕ) (σ : Fin n → Option (Fin d))
    (T U : Finset (Fin n)) (hUT : U ⊆ T)
    (hkeep : ∀ j ∈ T, ∀ i : Fin d, dPrime κ q ≤ i.val → σ j = some i → j ∈ U)
    (hbound : ∀ i : Fin d, dPrime κ q ≤ i.val →
      bucketProfile T w σ i ≤ (uTarget ℓ κ q (i.val + 1) : ℝ)) :
    let cut := dPrime κ q
    let B := U.val.map w
    ∃ z : Fin (d - cut + 1) → ℝ,
      z ∈ workProfiles (d - cut + 1) (jobsOf B.toList) ∩
        Set.Icc 0 (fun i => (recTargets ℓ κ q B i : ℝ)) ∧
      ∀ (t : Fin (d - cut)) (i : Fin d), i.val = cut + t.val →
        z t.castSucc = bucketProfile T w σ i := by
  classical
  let cut := dPrime κ q
  let B := U.val.map w
  let z (t : Fin (d - cut + 1)) :=
    ∑ j ∈ U.filter (fun j => tailSchedule cut σ j = t), (w j : ℝ)
  have htail (t : Fin (d - cut)) (i : Fin d) (hi : i.val = cut + t.val) :
      z t.castSucc = bucketProfile T w σ i := by
    dsimp [z, bucketProfile]
    congr 1
    ext j
    simp only [Finset.mem_filter, tailSchedule_castSucc_iff cut σ j t i hi]
    exact ⟨fun h => ⟨hUT h.1, h.2⟩, fun h => ⟨hkeep j h.1 i (by omega) h.2, h.2⟩⟩
  refine ⟨z, ⟨work_profile_on_occurrences U w (tailSchedule cut σ), ?_⟩, htail⟩
  constructor
  · intro t
    exact Finset.sum_nonneg fun _ _ => by positivity
  · intro t
    refine Fin.lastCases ?_ (fun r => ?_) t
    · have hlast : ¬(Fin.last (d - cut)).val < d - cut := by simp
      change z (Fin.last (d - cut)) ≤ (recTargets ℓ κ q B (Fin.last (d - cut)) : ℝ)
      rw [recTargets, if_neg hlast]
      have heq : ((B.sum : ℕ) : ℝ) = ∑ j ∈ U, (w j : ℝ) := by
        exact_mod_cast (show B.sum = ∑ j ∈ U, w j from rfl)
      rw [Rat.cast_natCast, heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    · let i : Fin d := ⟨cut + r.val, by have := r.isLt; omega⟩
      change z r.castSucc ≤ (recTargets ℓ κ q B r.castSucc : ℝ)
      have ht : r.castSucc.val < d - dPrime κ q := r.isLt
      rw [recTargets, if_pos ht, htail r i rfl]
      have heq : dPrime κ q + 1 + r.castSucc.val = i.val + 1 := by
        change dPrime κ q + 1 + r.val = cut + r.val + 1
        dsimp [cut]
        omega
      rw [heq]
      exact hbound i (by change cut ≤ cut + r.val; omega)

private theorem bucket_late_capacity {d ℓ : ℕ} (J : List ℕ) (κ : Fin d → ℚ) (q : ℚ)
    (f g : Fin J.length → ℕ) (lv gv : ℕ) (σ : Fin J.length → Option (Fin d))
    (hJ : JobsInRange ℓ J) (i : Fin d)
    (hcount : (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
      2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / (numK κ q : ℝ))) :
    let T := Finset.univ.filter fun j => f j = lv ∧ g j = gv
    bucketProfile T J.get σ i ≤ (uTarget ℓ κ q (i.val + 1) : ℝ) := by
  classical
  let T : Finset (Fin J.length) := Finset.univ.filter fun j => f j = lv ∧ g j = gv
  let B := (Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv
  have hsub : (T.filter (fun j => σ j = some i)) ⊆ B := by
    intro j hj
    simp [T, B] at hj ⊢
    exact ⟨hj.2, hj.1.1⟩
  have hJ' (j : Fin J.length) : (J.get j : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
    exact_mod_cast (hJ _ (List.get_mem J j)).2.le
  have hcard : ((T.filter (fun j => σ j = some i)).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card hsub
  change bucketProfile T J.get σ i ≤ _
  calc
    _ ≤ ((T.filter (fun j => σ j = some i)).card : ℝ) * (2 : ℝ) ^ (ℓ + 1) := by
      simpa [bucketProfile, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul _ (fun j => (J.get j : ℝ)) ((2 : ℝ) ^ (ℓ + 1)) (fun j _ => hJ' j)
    _ ≤ (2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / (numK κ q : ℝ))) *
        (2 : ℝ) ^ (ℓ + 1) :=
      mul_le_mul_of_nonneg_right (hcard.trans hcount) (by positivity)
    _ = _ := by
      rw [uTarget, kap_at_index κ i]
      push_cast
      rw [pow_succ]
      ring

private def CPGuarantee (d a C₁ c₁ : ℕ) (cp : CPProcedure) : Prop :=
  ∀ (ℓ k : ℕ) (B : Multiset ℕ) (t : Fin k → ℚ) (q₀ : ℚ), 1 ≤ k → k ≤ d → B ≠ 0 →
    IsAdmissibleComplete a ℓ B.toList t q₀ →
    (cp ℓ k B t q₀).toOuterMeasure
      {T | ¬ ApproxAdd (workProfiles k (jobsOf B.toList))
        ((fun x i => (x i : ℝ)) '' (T : Set (Fin k → ℚ)))
        (Set.Icc 0 (fun i => (t i : ℝ))) (cpError ℓ C₁ c₁ B t q₀)} ≤ ENNReal.ofReal q₀

private theorem failure_parameter_range {d : ℕ} (κ : Fin d → ℚ) (q : ℚ) (n : ℕ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hK : 0 < numK κ q) :
    0 < failQ0 κ q n ∧ failQ0 κ q n < 1 := by
  have hK' : (1 : ℚ) ≤ numK κ q := by exact_mod_cast hK
  have hG : 0 < numG κ q := by dsimp [numG]; positivity
  have hG' : (1 : ℚ) ≤ numG κ q := by exact_mod_cast hG
  have hR : 0 < numR κ q := by
    by_contra! he
    have hf := numR_failure_bound κ q hK hq₀
    have he₀ : numR κ q = 0 := by omega
    rw [he₀, pow_zero] at hf
    have hk : (1 : ℝ) ≤ numK κ q := by exact_mod_cast hK
    have hq : (q : ℝ) < 1 := by exact_mod_cast hq₁
    have ht := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * numK κ q)).mp hf
    linarith
  have hR' : (1 : ℚ) ≤ numR κ q := by exact_mod_cast hR
  have hKG : (1 : ℚ) ≤ (numK κ q : ℚ) * numG κ q :=
    one_le_mul_of_one_le_of_one_le hK' hG'
  have htotal : (1 : ℚ) ≤ (numK κ q : ℚ) * numG κ q + n := by
    have hn : (0 : ℚ) ≤ n := by positivity
    linarith
  have hdenom : (1 : ℚ) ≤ 3 * numR κ q * ((numK κ q : ℚ) * numG κ q + n) :=
    one_le_mul_of_one_le_of_one_le (by linarith) htotal
  have hdenom₀ : (0 : ℚ) < 3 * numR κ q * ((numK κ q : ℚ) * numG κ q + n) := by linarith
  unfold failQ0
  exact ⟨div_pos hq₀ hdenom₀, (div_lt_one hdenom₀).mpr (lt_of_lt_of_le hq₁ hdenom)⟩

private theorem polylog3_eps_nonneg (n ℓ c : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    0 ≤ polylog3 n (epsOf ℓ) q c := by
  have H₁ : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) ((by norm_num : (1 : ℝ) ≤ 2).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have H₂ : 0 ≤ Real.logb 2 (2 / epsOf ℓ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [epsOf, div_inv_eq_mul]
    have hp : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    linarith
  have H₃ : 0 ≤ Real.logb 2 (2 / q) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hq₀).mpr (by linarith))
  exact pow_nonneg (mul_nonneg (mul_nonneg H₁ H₂) H₃) _

private theorem empty_profile (k : ℕ) : workProfiles k (jobsOf ([] : List ℕ)) = {0} := by
  classical
  have hz (σ : Fin ([] : List ℕ).length → Fin k) : workProfile (jobsOf []) σ = 0 := by
    ext i
    simp [workProfile]
  ext x
  constructor
  · rintro ⟨σ, rfl⟩
    exact Set.mem_singleton_iff.mpr (hz σ)
  · intro hx
    have he : x = 0 := Set.mem_singleton_iff.mp hx
    exact ⟨fun i => Fin.elim0 i, (hz _).trans he.symm⟩

private theorem approximate_equal_set {k : ℕ} (S B : Set (Fin k → ℝ))
    (δ : Fin k → ℝ) (hS : S.Finite) (hpos : S ⊆ nonneg k) (hδ : 0 ≤ δ) :
    ApproxAdd S S B δ := by
  refine ⟨hS, hpos, hS, hpos, fun x hx => ⟨x, hx.1, ?_, ?_⟩, fun x hx => ⟨x, hx, ?_, ?_⟩⟩
  all_goals
    intro i
    have hi := hδ i
    change 0 ≤ δ i at hi
    dsimp
    linarith

private theorem recTargets_nonneg {d a ℓ : ℕ} (hd : 1 ≤ d)
    (κ : Fin d → ℚ) (q : ℚ) (hκ : KappaAdmissible a ℓ κ)
    (B : Multiset ℕ) (i : Fin (d - dPrime κ q + 1)) :
    0 ≤ recTargets ℓ κ q B i := by
  unfold recTargets
  split
  · rename_i hi
    let j : Fin d := ⟨dPrime κ q + i.val, by omega⟩
    rw [uTarget, show dPrime κ q + 1 + i.val = j.val + 1 by dsimp [j]; omega,
      kap_at_index κ j]
    have hj := (hκ.2 j).1
    positivity
  · positivity

private def callGood {d : ℕ} (ℓ C₁ c₁ : ℕ) (κ : Fin d → ℚ) (q q₀ : ℚ) (B : Multiset ℕ) :
    Set (Finset (Fin (d - dPrime κ q + 1) → ℚ)) :=
  {T | ApproxAdd (workProfiles (d - dPrime κ q + 1) (jobsOf B.toList))
    ((fun (x : Fin (d - dPrime κ q + 1) → ℚ) i => (x i : ℝ)) '' (T : Set _))
    (Set.Icc 0 (fun i => (recTargets ℓ κ q B i : ℝ)))
    (cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) q₀)}

private theorem callOrZero_bad_le {d a ℓ : ℕ} (J : List ℕ) (C₁ c₁ : ℕ) (cp : CPProcedure)
    (hcp : CPGuarantee d (6 * a) C₁ c₁ cp) (κ : Fin d → ℚ) (q : ℚ)
    (hadm : IsAdmissiblePartial a ℓ J κ q)
    (B : Multiset ℕ) (hmem : ∀ x ∈ B, x ∈ J) (hsize : B.card ≤ J.length)
    (q₀ : ℚ) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) :
    (callOrZero cp ℓ (d - dPrime κ q + 1) B (recTargets ℓ κ q B) q₀).toOuterMeasure
      (callGood ℓ C₁ c₁ κ q q₀ B)ᶜ ≤ ENNReal.ofReal q₀ := by
  classical
  by_cases hB : B = 0
  · subst B
    have hpos : ∀ i, 0 ≤ (recTargets ℓ κ q (0 : Multiset ℕ) i : ℝ) :=
      fun i => by exact_mod_cast recTargets_nonneg hadm.1 κ q hadm.2.2.2.2.2.1 0 i
    have hGood : ({0} : Finset (Fin (d - dPrime κ q + 1) → ℚ)) ∈ callGood ℓ C₁ c₁ κ q q₀ 0 := by
      change ApproxAdd _ _ _ _
      have hEmpty (xs : List ℕ) (h : xs = []) :
          workProfiles (d - dPrime κ q + 1) (jobsOf xs) = {0} := by
        subst xs
        exact empty_profile _
      rw [hEmpty _ Multiset.toList_zero]
      simp only [Finset.coe_singleton, Set.image_singleton]
      have hv : (fun i : Fin (d - dPrime κ q + 1) => ((0 : Fin (d - dPrime κ q + 1) → ℚ) i : ℝ)) = 0 :=
        by ext; simp
      rw [hv]
      refine approximate_equal_set _ _ _ (Set.finite_singleton 0) ?_ ?_
      · rintro x hx
        have he := Set.mem_singleton_iff.mp hx
        subst x
        exact fun _ => le_rfl
      · intro i
        change 0 ≤ cpError ℓ C₁ c₁ 0 (recTargets ℓ κ q 0) q₀ i
        unfold cpError
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by positivity) (by unfold epsOf; positivity)) (hpos i))
          (polylog3_eps_nonneg _ _ _ _ (by exact_mod_cast hq₀) (by exact_mod_cast hq₁.le))
    rw [callOrZero, if_pos rfl, PMF.toOuterMeasure_pure_apply]
    simp [hGood]
  · rw [callOrZero, if_neg hB]
    have hPrime := dPrime_bounds hadm.1 κ q
    exact hcp ℓ (d - dPrime κ q + 1) B (recTargets ℓ κ q B) q₀ (by omega) (by omega)
      hB (recursive_call_admissible J κ q hadm B hB hmem hsize q₀ hq₀ hq₁)


private def earlyInBucket {n d : ℕ} (T : Finset (Fin n)) (σ : Fin n → Option (Fin d)) (cut : ℕ) :
    Finset (Fin n) := T.filter (fun j => ∃ i : Fin d, i.val < cut ∧ σ j = some i)

private theorem earlyInBucket_eq {d : ℕ} (J : List ℕ) (κ : Fin d → ℚ) (q : ℚ)
    (f g : Fin J.length → ℕ) (lv gv : ℕ) (σ : Fin J.length → Option (Fin d)) :
    earlyInBucket (Finset.univ.filter fun j => f j = lv ∧ g j = gv) σ (dPrime κ q) =
      (earlyOccurrences σ f lv (dPrime κ q)).filter (fun j => g j = gv) := by
  ext j
  simp only [earlyInBucket, earlyOccurrences, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨hf, hg⟩, i, hi, hσ⟩
    exact ⟨⟨i, hi, hσ, hf⟩, hg⟩
  · rintro ⟨⟨i, hi, hσ, hf⟩, hg⟩
    exact ⟨⟨hf, hg⟩, i, hi, hσ⟩

private theorem bucket_early_choices {n d : ℕ} (T : Finset (Fin n)) (w : Fin n → ℕ)
    (σ : Fin n → Option (Fin d)) (cut : ℕ) (hcard : (earlyInBucket T σ cut).card ≤ 1) :
    (∀ i : Fin d, i.val < cut → bucketProfile T w σ i = 0) ∨
    ∃ (j : Fin n) (i : Fin d), j ∈ T ∧ σ j = some i ∧ i.val < cut ∧
      ∀ t : Fin d, t.val < cut → bucketProfile T w σ t = if i = t then (w j : ℝ) else 0 := by
  classical
  let E := earlyInBucket T σ cut
  have hsub (t : Fin d) (ht : t.val < cut) :
      T.filter (fun k => σ k = some t) ⊆ E := fun k hk =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, t, ht, (Finset.mem_filter.mp hk).2⟩
  by_cases he : E = ∅
  · left
    intro t ht
    have ht₀ : T.filter (fun k => σ k = some t) = ∅ := by
      apply Finset.subset_empty.mp
      simpa [he] using hsub t ht
    simp [bucketProfile, ht₀]
  · right
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hj' := Finset.mem_filter.mp hj
    obtain ⟨i, hi, hσ⟩ := hj'.2
    have hE : E = {j} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj)
      simpa using hcard
    refine ⟨j, i, hj'.1, hσ, hi, fun t ht => ?_⟩
    have hs : T.filter (fun k => σ k = some t) ⊆ {j} := (hE ▸ hsub t ht)
    by_cases hit : i = t
    · subst t
      have ht₁ : T.filter (fun k => σ k = some i) = {j} :=
        Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hj'.1, hσ⟩))
      simp [bucketProfile, ht₁]
    · have ht₀ : T.filter (fun k => σ k = some t) = ∅ := by
        apply Finset.subset_empty.mp
        intro k hk
        have hkj : k = j := Finset.mem_singleton.mp (hs hk)
        subst k
        have hk' := (Finset.mem_filter.mp hk).2
        exact (hit (Option.some.inj (hσ.symm.trans hk'))).elim
      simp [bucketProfile, ht₀, hit]

private theorem erased_job_mem_original (J : List ℕ) (f g : Fin J.length → ℕ)
    (lv gv a x : ℕ) (hx : x ∈ (subJobs J f g lv gv).erase a) : x ∈ J :=
  subJobs_mem_original J f g lv gv (Multiset.mem_of_mem_erase hx)

private theorem polylog3_mono_jobs (b n ℓ c : ℕ) (q : ℝ) (hbn : b ≤ n)
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    polylog3 b (epsOf ℓ) q c ≤ polylog3 n (epsOf ℓ) q c := by
  have H₁ : (0 : ℝ) ≤ Real.logb 2 ((b : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) ((by norm_num : (1 : ℝ) ≤ 2).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg b)))
  have H₂ : 0 ≤ Real.logb 2 (2 / epsOf ℓ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [epsOf, div_inv_eq_mul]
    have hp : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    linarith
  have H₃ : 0 ≤ Real.logb 2 (2 / q) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hq₀).mpr (by linarith))
  have H : Real.logb 2 ((b : ℝ) + 2) ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (add_le_add (Nat.cast_le.mpr hbn) le_rfl)
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg H₁ H₂) H₃)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H H₂) H₃) c

private noncomputable def bucketError {d : ℕ} (ℓ C₁ c₁ n : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (i : Fin d) : ℝ :=
  if i.val < dPrime κ q then 0 else
    C₁ * epsOf ℓ * (uTarget ℓ κ q (i.val + 1) : ℝ) *
      polylog3 n (epsOf ℓ) (failQ0 κ q n) c₁

private theorem placed_bucket_approximation {n d a : ℕ} (ℓ C₁ c₁ nJ : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (hκ : KappaAdmissible a ℓ κ) (hcut : dPrime κ q ≤ d)
    (hq₀ : 0 < failQ0 κ q nJ) (hq₁ : failQ0 κ q nJ < 1)
    (B : Multiset ℕ) (hcard : B.card ≤ nJ)
    (T : Finset (Fin n)) (w : Fin n → ℕ) (σ : Fin n → Option (Fin d))
    (i₀ : Option (Fin d)) (value : ℕ)
    (hzEarly : ∀ i : Fin d, i.val < dPrime κ q →
      bucketProfile T w σ i = if i₀ = some i then (value : ℝ) else 0)
    (z : Fin (d - dPrime κ q + 1) → ℝ)
    (hzTail : ∀ (t : Fin (d - dPrime κ q)) (i : Fin d), i.val = dPrime κ q + t.val →
        z t.castSucc = bucketProfile T w σ i)
    (y : Fin (d - dPrime κ q) → ℚ)
    (hy : ∀ t, |(y t : ℝ) - z t.castSucc| ≤
      cpError ℓ C₁ c₁ B (recTargets ℓ κ q B) (failQ0 κ q nJ) t.castSucc) :
    ∀ i, |(place κ q value i₀ y i : ℝ) - bucketProfile T w σ i| ≤ bucketError ℓ C₁ c₁ nJ κ q i := by
  intro i
  by_cases hi : i.val < dPrime κ q
  · have hno : ¬(dPrime κ q ≤ i.val ∧ i.val - dPrime κ q < d - dPrime κ q) := by omega
    rw [place, dif_neg hno, bucketError, if_pos hi, hzEarly i hi]
    by_cases he : i₀ = some i <;> simp [he]
  · have htail : dPrime κ q ≤ i.val ∧ i.val - dPrime κ q < d - dPrime κ q := by
      have := i.isLt
      omega
    let t : Fin (d - dPrime κ q) := ⟨i.val - dPrime κ q, htail.2⟩
    have hidx : i.val = dPrime κ q + t.val := by dsimp [t]; omega
    rw [place, dif_pos htail, bucketError, if_neg hi, ← hzTail t i hidx]
    refine (hy t).trans ?_
    have hlt : t.castSucc.val < d - dPrime κ q := t.isLt
    have hi' : dPrime κ q + 1 + t.castSucc.val = i.val + 1 := by
      change dPrime κ q + 1 + t.val = i.val + 1
      omega
    rw [cpError, recTargets, if_pos hlt, hi']
    apply mul_le_mul_of_nonneg_left
    · exact polylog3_mono_jobs _ _ _ _ _ hcard (by exact_mod_cast hq₀) (by exact_mod_cast hq₁.le)
    · have hkap : (0 : ℝ) ≤ κ i := by
        have hk := (hκ.2 i).1
        exact_mod_cast hk.trans' (by norm_num : (0 : ℚ) ≤ 1)
      unfold epsOf uTarget
      rw [kap_at_index κ i]
      push_cast
      positivity

private noncomputable def leafFromCalls {d : ℕ} (ℓ C₁ c₁ nJ : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (B : Multiset ℕ)
    (T0 : Finset (Fin (d - dPrime κ q + 1) → ℚ))
    (Ts : List (ℕ × Finset (Fin (d - dPrime κ q + 1) → ℚ))) : Finset (Fin d → ℚ) := by
  classical
  let q₀ := failQ0 κ q nJ
  exact axisClose
    ((piProj ℓ C₁ c₁ κ q B q₀ T0).image (place κ q 0 none) ∪
      (Ts.map fun aT =>
        (Finset.univ.filter fun i : Fin d => i.val < dPrime κ q).biUnion fun i =>
          (piProj ℓ C₁ c₁ κ q (B.erase aT.1) q₀ aT.2).image
            (place κ q aT.1 (some i))).foldr (· ∪ ·) ∅)

private theorem axisClose_mem_of_mem {d : ℕ} {x : Fin d → ℚ} {X : Finset (Fin d → ℚ)}
    (hx : x ∈ X) : x ∈ axisClose X := by
  classical
  simpa only [axisClose, Finset.mem_union] using
    (show (x ∈ X ∨ x ∈ ({0} : Finset (Fin d → ℚ))) ∨
      x ∈ X.biUnion (fun z => Finset.univ.image (fun j => Pi.single j (z j))) from Or.inl (Or.inl hx))

private theorem mem_foldr_union_of_mem {α : Type*} [DecidableEq α] {x : α}
    {sets : List (Finset α)} {X : Finset α} (hX : X ∈ sets) (hx : x ∈ X) :
    x ∈ sets.foldr (· ∪ ·) ∅ := by
  induction sets with
  | nil => simp at hX
  | cons head tail ih =>
    rcases List.mem_cons.mp hX with rfl | h
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih h)

private theorem forall₂_tagged_choice {α β : Type*} {good : α → β → Prop}
    {xs : List α} {ys : List (α × β)}
    (h : List.Forall₂ (fun a b => b.1 = a ∧ good a b.2) xs ys) {a : α} (ha : a ∈ xs) :
    ∃ b, (a, b) ∈ ys ∧ good a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b' xs ys hhead _ ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact ⟨b'.2, List.mem_cons.mpr (Or.inl (Prod.ext hhead.1.symm rfl)), hhead.2⟩
    · obtain ⟨b, hb, hg⟩ := ih ht
      exact ⟨b, List.mem_cons_of_mem _ hb, hg⟩


private def bucketGood {n d : ℕ} (ℓ C₁ c₁ nJ : ℕ) (κ : Fin d → ℚ) (q : ℚ)
    (T : Finset (Fin n)) (w : Fin n → ℕ) (σ : Fin n → Option (Fin d)) :
    Set (Finset (Fin d → ℚ)) :=
  {L | ∃ x ∈ L, ∀ i, |(x i : ℝ) - bucketProfile T w σ i| ≤ bucketError ℓ C₁ c₁ nJ κ q i}

private theorem assembled_leaf_good {n d a : ℕ} (ℓ C₁ c₁ nJ : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (hκ : KappaAdmissible a ℓ κ) (hcut : dPrime κ q ≤ d)
    (hq₀ : 0 < failQ0 κ q nJ) (hq₁ : failQ0 κ q nJ < 1)
    (T : Finset (Fin n)) (w : Fin n → ℕ) (σ : Fin n → Option (Fin d))
    (hcard : T.card ≤ nJ) (hearly : (earlyInBucket T σ (dPrime κ q)).card ≤ 1)
    (hbound : ∀ i : Fin d, dPrime κ q ≤ i.val →
      bucketProfile T w σ i ≤ (uTarget ℓ κ q (i.val + 1) : ℝ))
    (T0 : Finset (Fin (d - dPrime κ q + 1) → ℚ))
    (Ts : List (ℕ × Finset (Fin (d - dPrime κ q + 1) → ℚ)))
    (h0 : T0 ∈ callGood ℓ C₁ c₁ κ q (failQ0 κ q nJ) (T.val.map w))
    (hs : List.Forall₂ (fun a b => b.1 = a ∧
      b.2 ∈ callGood ℓ C₁ c₁ κ q (failQ0 κ q nJ) ((T.val.map w).erase a))
      ((T.val.map w).toFinset.toList) Ts) :
    leafFromCalls ℓ C₁ c₁ nJ κ q (T.val.map w) T0 Ts ∈
      bucketGood ℓ C₁ c₁ nJ κ q T w σ := by
  classical
  let B := T.val.map w
  let q₀ := failQ0 κ q nJ
  have hB : B.card ≤ nJ := by simpa [B] using hcard
  rcases bucket_early_choices T w σ (dPrime κ q) hearly with hzero | ⟨j, i, hj, hσ, hi, hsingle⟩
  · obtain ⟨z, hz, hzt⟩ :=
      bucket_tail_is_feasible ℓ κ q hcut w σ T T (subset_rfl)
        (fun _ hj _ _ _ => hj) hbound
    obtain ⟨y, hy, hye⟩ := complete_profile_projects_to_leaf ℓ C₁ c₁ κ q B q₀ T0 z hz h0
    refine ⟨place κ q 0 none y, ?_, ?_⟩
    · apply axisClose_mem_of_mem
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    · exact placed_bucket_approximation ℓ C₁ c₁ nJ κ q hκ hcut hq₀ hq₁ B hB T w σ none 0
        (by simpa using hzero) z hzt y hye
  · let U := T.erase j
    have hkeep (k : Fin n) (hk : k ∈ T) (t : Fin d) (ht : dPrime κ q ≤ t.val)
        (hσ' : σ k = some t) : k ∈ U := by
      apply Finset.mem_erase.mpr
      refine ⟨?_, hk⟩
      rintro rfl
      have hit : i = t := Option.some.inj (hσ.symm.trans hσ')
      subst t
      omega
    have hmap : U.val.map w = B.erase (w j) := mapped_erase_occurrence T w hj
    have hb : w j ∈ B.toFinset.toList := by
      simpa [B] using (Multiset.mem_map.mpr ⟨j, hj, rfl⟩ : w j ∈ T.val.map w)
    obtain ⟨S, hmem, hg⟩ := forall₂_tagged_choice hs hb
    obtain ⟨z, hz, hzt⟩ :=
      bucket_tail_is_feasible ℓ κ q hcut w σ T U (Finset.erase_subset _ _) hkeep hbound
    rw [hmap] at hz
    obtain ⟨y, hy, hye⟩ := complete_profile_projects_to_leaf ℓ C₁ c₁ κ q (B.erase (w j)) q₀ S z hz hg
    have hsize : (B.erase (w j)).card ≤ nJ := Multiset.card_le_card (Multiset.erase_le _ _)
      |>.trans hB
    refine ⟨place κ q (w j) (some i) y, ?_, ?_⟩
    · apply axisClose_mem_of_mem
      apply Finset.mem_union_right
      apply mem_foldr_union_of_mem (List.mem_map.mpr ⟨(w j, S), hmem, rfl⟩)
      exact Finset.mem_biUnion.mpr ⟨i, by simpa using hi, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    · exact placed_bucket_approximation ℓ C₁ c₁ nJ κ q hκ hcut hq₀ hq₁ (B.erase (w j)) hsize T w σ
        (some i) (w j) (by simpa only [Option.some.injEq] using hsingle) z hzt y hye

private theorem leaf_no_tail_good {n d : ℕ} (ℓ C₁ c₁ nJ : ℕ)
    (κ : Fin d → ℚ) (q : ℚ) (hcut : dPrime κ q = d)
    (T : Finset (Fin n)) (w : Fin n → ℕ) (σ : Fin n → Option (Fin d))
    (hearly : (earlyInBucket T σ (dPrime κ q)).card ≤ 1) :
    (by
      classical
      exact axisClose (insert 0 ((T.val.map w).toFinset.biUnion fun a =>
        Finset.univ.image fun i => Pi.single i (a : ℚ)))) ∈ bucketGood ℓ C₁ c₁ nJ κ q T w σ := by
  classical
  rcases bucket_early_choices T w σ (dPrime κ q) hearly with hzero | ⟨j, i, hj, _, _, hsingle⟩
  · refine ⟨0, axisClose_mem_of_mem (Finset.mem_insert_self _ _), ?_⟩
    intro t
    have ht : t.val < dPrime κ q := by rw [hcut]; exact t.isLt
    rw [bucketError, if_pos ht, hzero t ht]
    simp
  · have hmem : w j ∈ (T.val.map w).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨j, hj, rfl⟩)
    refine ⟨Pi.single i (w j : ℚ), axisClose_mem_of_mem ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w j, hmem,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    · intro t
      have ht : t.val < dPrime κ q := by rw [hcut]; exact t.isLt
      rw [bucketError, if_pos ht, hsingle t ht, Pi.single_apply]
      by_cases hit : i = t <;> simp [hit, eq_comm]


private theorem leaf_failure_le {d a ℓ : ℕ} (J : List ℕ) (C₁ c₁ : ℕ) (cp : CPProcedure)
    (hcp : CPGuarantee d (6 * a) C₁ c₁ cp) (κ : Fin d → ℚ) (q : ℚ)
    (hadm : IsAdmissiblePartial a ℓ J κ q)
    (f g : Fin J.length → ℕ) (lv gv : ℕ) (σ : Fin J.length → Option (Fin d))
    (hK : 0 < numK κ q)
    (hearly : ((earlyOccurrences σ f lv (dPrime κ q)).filter (fun j => g j = gv)).card ≤ 1)
    (hbound : ∀ i : Fin d, dPrime κ q ≤ i.val →
      (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
      2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / (numK κ q : ℝ))) :
    let T := Finset.univ.filter fun j => f j = lv ∧ g j = gv
    let B := subJobs J f g lv gv
    (leafLaw cp ℓ C₁ c₁ κ q J.length B).toOuterMeasure
      (bucketGood ℓ C₁ c₁ J.length κ q T J.get σ)ᶜ ≤
      (1 + B.card : ℝ≥0∞) * ENNReal.ofReal (failQ0 κ q J.length : ℝ) := by
  classical
  rcases hadm with ⟨hd, hℓ, hJ, hlen, hmass, hκ, hq₀, hq₁⟩
  have hadm : IsAdmissiblePartial a ℓ J κ q := ⟨hd, hℓ, hJ, hlen, hmass, hκ, hq₀, hq₁⟩
  let T : Finset (Fin J.length) := Finset.univ.filter fun j => f j = lv ∧ g j = gv
  let B := subJobs J f g lv gv
  let q₀ := failQ0 κ q J.length
  let Δ : ℝ≥0∞ := ENNReal.ofReal (q₀ : ℝ)
  let good := bucketGood ℓ C₁ c₁ J.length κ q T J.get σ
  change (leafLaw cp ℓ C₁ c₁ κ q J.length B).toOuterMeasure goodᶜ ≤ (1 + B.card) * Δ
  have hearly' : (earlyInBucket T σ (dPrime κ q)).card ≤ 1 := by
    rw [earlyInBucket_eq J κ q f g lv gv σ]
    exact hearly
  have hcard : T.card ≤ J.length := by
    simpa using (Finset.card_le_univ T)
  by_cases hcut : dPrime κ q = d
  · rw [leafLaw, if_pos hcut, PMF.toOuterMeasure_pure_apply]
    have hx := leaf_no_tail_good ℓ C₁ c₁ J.length κ q hcut T J.get σ hearly'
    rw [if_neg (fun h => h hx)]
    exact bot_le
  · have hq := failure_parameter_range κ q J.length hq₀ hq₁ hK
    have hsize := subJobs_card_le_original J f g lv gv
    have hbad₀ := callOrZero_bad_le J C₁ c₁ cp hcp κ q hadm B
      (fun _ hx => subJobs_mem_original J f g lv gv hx) hsize q₀ hq.1 hq.2
    let k := d - dPrime κ q + 1
    let C := Finset (Fin k → ℚ)
    let e (b : ℕ) : PMF (ℕ × C) :=
      (callOrZero cp ℓ k (B.erase b) (recTargets ℓ κ q (B.erase b)) q₀).map (Prod.mk b)
    let ok (b : ℕ) : Set (ℕ × C) :=
      {x | x.1 = b ∧ x.2 ∈ callGood ℓ C₁ c₁ κ q q₀ (B.erase b)}
    let items := B.toFinset.toList
    have hbad (b : ℕ) (hb : b ∈ items) : (e b).toOuterMeasure (ok b)ᶜ ≤ Δ := by
      change ((callOrZero cp ℓ k (B.erase b) (recTargets ℓ κ q (B.erase b)) q₀).map
        (Prod.mk b)).toOuterMeasure (ok b)ᶜ ≤ Δ
      rw [PMF.toOuterMeasure_map_apply]
      have heq : (Prod.mk b) ⁻¹' (ok b)ᶜ = (callGood ℓ C₁ c₁ κ q q₀ (B.erase b))ᶜ := by
        ext x
        simp [ok]
      rw [heq]
      exact callOrZero_bad_le J C₁ c₁ cp hcp κ q hadm (B.erase b)
        (fun x hx => erased_job_mem_original J f g lv gv b x hx)
        ((Multiset.card_le_card (Multiset.erase_le _ _)).trans hsize) q₀ hq.1 hq.2
    let badDraws : Set (List (ℕ × C)) := {xs | ¬ List.Forall₂ (fun b x => x ∈ ok b) items xs}
    have hdraw : (items.mapM e).toOuterMeasure badDraws ≤ (B.card : ℝ≥0∞) * Δ := by
      apply (indexed_draw_failure_le items e ok (fun _ => Δ) hbad).trans
      have hf : (items.map fun _ => Δ).sum = (items.length : ℝ≥0∞) * Δ := by
        simp [List.map_const', nsmul_eq_mul]
      rw [hf]
      exact mul_le_mul_of_nonneg_right (by simpa [items] using
        (show (B.toFinset.card : ℝ≥0∞) ≤ B.card by exact_mod_cast Multiset.toFinset_card_le B)) (by positivity)
    rw [leafLaw, if_neg hcut]
    change ((callOrZero cp ℓ k B (recTargets ℓ κ q B) q₀).bind fun T0 =>
      (items.mapM e).bind fun Ts => PMF.pure (leafFromCalls ℓ C₁ c₁ J.length κ q B T0 Ts)).toOuterMeasure
      goodᶜ ≤ _
    rw [add_mul, one_mul]
    refine bound_bad_outputs_of_bind _ _ _ _ _ _ hbad₀ (fun T0 hT0 => ?_)
    rw [Set.mem_compl_iff, not_not] at hT0
    have hpure (Ts : List (ℕ × C)) (hTs : Ts ∉ badDraws) :
        (PMF.pure (leafFromCalls ℓ C₁ c₁ J.length κ q B T0 Ts)).toOuterMeasure goodᶜ ≤ 0 := by
      have hl : List.Forall₂ (fun b x => x ∈ ok b) items Ts := not_not.mp hTs
      have hgood : leafFromCalls ℓ C₁ c₁ J.length κ q B T0 Ts ∈ good :=
        assembled_leaf_good ℓ C₁ c₁ J.length κ q hκ (dPrime_bounds hd κ q).2
          hq.1 hq.2 T J.get σ hcard hearly'
          (fun i hi => bucket_late_capacity J κ q f g lv gv σ hJ i (hbound i hi)) T0 Ts hT0 hl
      simp [PMF.toOuterMeasure_pure_apply, hgood]
    simpa only [add_zero] using bound_bad_outputs_of_bind (items.mapM e) _ badDraws goodᶜ
      ((B.card : ℝ≥0∞) * Δ) 0 hdraw hpure


private theorem sum_buckets {n K G : ℕ} {M : Type*} [AddCommMonoid M]
    (T : Finset (Fin n)) (f : Fin n → ℕ) (g : ℕ → Fin n → ℕ)
    (hf : ∀ j, f j < K) (hg : ∀ lv < K, ∀ j, g lv j < G) (w : Fin n → M) :
    (∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G,
      ∑ j ∈ T.filter (fun j => f j = lv ∧ g lv j = gv), w j) = ∑ j ∈ T, w j := by
  calc
    _ = ∑ lv ∈ Finset.range K, ∑ j ∈ T.filter (fun j => f j = lv), w j := by
      apply Finset.sum_congr rfl
      intro lv hlv
      have hmaps : ∀ j ∈ T.filter (fun j => f j = lv), g lv j ∈ Finset.range G :=
        fun j _ => Finset.mem_range.mpr (hg lv (Finset.mem_range.mp hlv) j)
      simpa only [Finset.filter_filter] using (Finset.sum_fiberwise_of_maps_to hmaps w)
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.mpr (hf j)) w

private theorem sum_bucket_profiles {d : ℕ} (J : List ℕ) {K G : ℕ}
    (f : Fin J.length → ℕ) (g : ℕ → Fin J.length → ℕ)
    (hf : ∀ j, f j < K) (hg : ∀ lv < K, ∀ j, g lv j < G)
    (σ : Fin J.length → Option (Fin d)) (i : Fin d) :
    (∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G,
      bucketProfile (Finset.univ.filter fun j => f j = lv ∧ g lv j = gv) J.get σ i) =
      partialProfile (jobsOf J) σ i := by
  have h := sum_buckets (Finset.univ.filter fun j => σ j = some i) f g hf hg (fun j => (J.get j : ℝ))
  simpa only [bucketProfile, partialProfile, jobsOf, Finset.filter_filter, and_comm] using h

private theorem sum_subJobs_cards (J : List ℕ) {K G : ℕ} (f g : Fin J.length → ℕ)
    (hf : ∀ j, f j < K) (hg : ∀ j, g j < G) :
    (∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G, (subJobs J f g lv gv).card) = J.length := by
  simp only [subJobs, Multiset.card_map]
  change (∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G,
    (Finset.univ.filter fun j => f j = lv ∧ g j = gv).card) = J.length
  simpa only [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_fin] using
    (sum_buckets Finset.univ f (fun _ => g) hf (fun _ _ => hg) (fun _ => (1 : ℕ)))

private theorem sum_profile_approximation {d K G R : ℕ} (J : List ℕ)
    (f : Fin J.length → ℕ) (g : ℕ → Fin J.length → ℕ)
    (hf : ∀ j, f j < K) (hg : ∀ lv < K, ∀ j, g lv j < G)
    (r : ℕ → ℕ) (hr : ∀ lv < K, r lv < R)
    (σ : Fin J.length → Option (Fin d)) (leaf : ℕ → ℕ → ℕ → Set (Fin d → ℚ))
    (δ : Fin d → ℝ)
    (hgood : ∀ lv < K, ∀ gv < G, ∃ x ∈ leaf (r lv) lv gv, ∀ i,
      |(x i : ℝ) - bucketProfile (Finset.univ.filter fun j => f j = lv ∧ g lv j = gv) J.get σ i| ≤ δ i) :
    ∃ x ∈ (∑ lv ∈ Finset.range K, ⋃ r' ∈ Finset.range R,
        ∑ gv ∈ Finset.range G, leaf r' lv gv),
      ∀ i, |(x i : ℝ) - partialProfile (jobsOf J) σ i| ≤ (K : ℝ) * G * δ i := by
  classical
  let x (lv gv : ℕ) : Fin d → ℚ :=
    if h : lv < K ∧ gv < G then (hgood lv h.1 gv h.2).choose else 0
  have hx (lv : ℕ) (hlv : lv < K) (gv : ℕ) (hgv : gv < G) :
      x lv gv ∈ leaf (r lv) lv gv ∧ ∀ i, |(x lv gv i : ℝ) -
        bucketProfile (Finset.univ.filter fun j => f j = lv ∧ g lv j = gv) J.get σ i| ≤ δ i := by
    have h : lv < K ∧ gv < G := ⟨hlv, hgv⟩
    simpa only [x, dif_pos h] using (hgood lv hlv gv hgv).choose_spec
  refine ⟨∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G, x lv gv, ?_, ?_⟩
  · apply Set.finsetSum_mem_finsetSum
    intro lv hlv
    have hlv' := Finset.mem_range.mp hlv
    apply Set.mem_iUnion.mpr
    refine ⟨r lv, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (hr lv hlv'), ?_⟩⟩
    exact Set.finsetSum_mem_finsetSum _ _ _ (fun gv hgv => (hx lv hlv' gv (Finset.mem_range.mp hgv)).1)
  · intro i
    let b (lv gv : ℕ) := bucketProfile
      (Finset.univ.filter fun j => f j = lv ∧ g lv j = gv) J.get σ i
    rw [← sum_bucket_profiles J f g hf hg σ i]
    simp only [Finset.sum_apply, Rat.cast_sum]
    change |(∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G, (x lv gv i : ℝ)) -
      (∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G, b lv gv)| ≤ _
    simp only [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ lv ∈ Finset.range K, |∑ gv ∈ Finset.range G, ((x lv gv i : ℝ) - b lv gv)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ lv ∈ Finset.range K, ∑ _gv ∈ Finset.range G, δ i := by
        apply Finset.sum_le_sum
        intro lv hlv
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum fun gv hgv => (hx lv (Finset.mem_range.mp hlv) gv (Finset.mem_range.mp hgv)).2 i
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]


private theorem forall₂_find_tagged_good {α β : Type*} [DecidableEq α] {good : α → β → Prop}
    {xs : List α} {ys : List (α × β)}
    (h : List.Forall₂ (fun a b => b.1 = a ∧ good a b.2) xs ys) {a : α} (ha : a ∈ xs) :
    ∃ b, ys.find? (fun pair => decide (pair.1 = a)) = some (a, b) ∧ good a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b' xs ys hhead _ ih =>
    by_cases hmatch : a' = a
    · subst a'
      have he : b' = (a, b'.2) := Prod.ext hhead.1 rfl
      exact ⟨b'.2, by simpa [hhead.1] using congrArg some he, hhead.2⟩
    · obtain ⟨b, hb, hg⟩ := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hmatch))
      exact ⟨b, by simpa [hhead.1, hmatch] using hb, hg⟩

private theorem bound_bad_outputs_of_bind_on_support {α β : Type} (p : PMF α) (next : α → PMF β)
    (badInput : Set α) (badOutput : Set β) (a b : ℝ≥0∞)
    (ha : p.toOuterMeasure badInput ≤ a)
    (hb : ∀ x ∈ p.support, x ∉ badInput → (next x).toOuterMeasure badOutput ≤ b) :
    (p.bind next).toOuterMeasure badOutput ≤ a + b := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ (∑' x, (badInput.indicator (fun y => p y) x + p x * b)) := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · by_cases hx : x ∈ badInput
        · rw [Set.indicator_of_mem hx]
          calc
            _ ≤ p x * 1 := mul_le_mul_of_nonneg_left (outcome_measure_le_one (next x) badOutput) (by positivity)
            _ ≤ _ := by simp
        · rw [Set.indicator_of_notMem hx, zero_add]
          exact mul_le_mul_of_nonneg_left (hb x ((PMF.mem_support_iff _ _).mpr hpx) hx) (by positivity)
    _ = p.toOuterMeasure badInput + b := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
        PMF.toOuterMeasure_apply]
    _ ≤ _ := add_le_add ha le_rfl

private def partitionTriples (R K G : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range R).flatMap fun r => (List.range K).flatMap fun lv =>
    (List.range G).map fun gv => (r, lv, gv)

private theorem partitionTriples_mem {R K G : ℕ} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ partitionTriples R K G) : x.1 < R ∧ x.2.1 < K ∧ x.2.2 < G := by
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨lv, hlv, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hx
  exact ⟨List.mem_range.mp hr, List.mem_range.mp hlv, List.mem_range.mp hgv⟩

private theorem list_sum_flatMap {α β M : Type*} [AddMonoid M]
    (xs : List α) (f : α → List β) (h : β → M) :
    ((xs.flatMap f).map h).sum = (xs.map fun x => ((f x).map h).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x :=
  (List.toFinset_range n ▸ List.sum_toFinset f (List.nodup_range)).symm

private theorem sum_partitionTriples {M : Type*} [AddCommMonoid M] (R K G : ℕ)
    (f : (ℕ × ℕ × ℕ) → M) :
    ((partitionTriples R K G).map f).sum =
      ∑ r ∈ Finset.range R, ∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G, f (r, lv, gv) := by
  simp only [partitionTriples, list_sum_flatMap, List.map_map, Function.comp_def, list_sum_range]

private theorem subJobs_call_count (J : List ℕ) {K G R : ℕ}
    (f : Fin J.length → ℕ) (g : ℕ → Fin J.length → ℕ)
    (hf : ∀ j, f j < K) (hg : ∀ r < R, ∀ j, g r j < G) :
    ((partitionTriples R K G).map (fun x => 1 + (subJobs J f (g x.1) x.2.1 x.2.2).card)).sum =
      R * (K * G + J.length) := by
  rw [sum_partitionTriples]
  have h (r : ℕ) (hr : r ∈ Finset.range R) :
      (∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G, (1 + (subJobs J f (g r) lv gv).card)) =
        K * G + J.length := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [sum_subJobs_cards J f (g r) hf (hg r (Finset.mem_range.mp hr))]
    rfl
  rw [Finset.sum_congr rfl h]
  simp


private theorem outcome_of_leaf_draws {d a ℓ : ℕ} (J : List ℕ) (C₁ c₁ : ℕ)
    (cp : CPProcedure) (hcp : CPGuarantee d (6 * a) C₁ c₁ cp)
    (κ : Fin d → ℚ) (q : ℚ) (hadm : IsAdmissiblePartial a ℓ J κ q)
    (σ : Fin J.length → Option (Fin d))
    (f : Fin J.length → ℕ) (gs : List (Fin J.length → ℕ))
    (hf : ∀ j, f j < numK κ q)
    (hg : ∀ r < numR κ q, ∀ j, gs.getD r (fun _ => 0) j < numG κ q)
    (hsep : ∀ lv : Fin (numK κ q), ∃ r < numR κ q,
      ∀ gv : Fin (numG κ q), ((earlyOccurrences σ f lv.val (dPrime κ q)).filter
        (fun j => gs.getD r (fun _ => 0) j = gv.val)).card ≤ 1)
    (hbound : ∀ (lv : ℕ), lv < numK κ q → ∀ i : Fin d, dPrime κ q ≤ i.val →
      (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
        2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / (numK κ q : ℝ))) :
    let K := numK κ q
    let R := numR κ q
    let G := numG κ q
    let g := fun r => gs.getD r (fun _ => 0)
    let draws := (partitionTriples R K G).mapM fun x =>
      (leafLaw cp ℓ C₁ c₁ κ q J.length (subJobs J f (g x.1) x.2.1 x.2.2)).map fun L => (x, L)
    let output := fun (leaves : List ((ℕ × ℕ × ℕ) × Finset (Fin d → ℚ))) =>
      let leaf := fun r lv gv => ((leaves.find? fun e => e.1 = (r, lv, gv)).map Prod.snd).getD ∅
      (∑ lv ∈ Finset.range K, ⋃ r ∈ Finset.range R,
        ∑ gv ∈ Finset.range G, (leaf r lv gv : Set (Fin d → ℚ)))
    (draws.map output).toOuterMeasure
      {S | ¬ ∃ x ∈ S, ∀ i, |(x i : ℝ) - partialProfile (jobsOf J) σ i| ≤
          (K : ℝ) * G * bucketError ℓ C₁ c₁ J.length κ q i} ≤ ENNReal.ofReal ((q : ℝ) / 3) := by
  classical
  let K := numK κ q
  let R := numR κ q
  let G := numG κ q
  let g := fun r => gs.getD r (fun _ => 0)
  let X := ℕ × ℕ × ℕ
  let Y := Finset (Fin d → ℚ)
  let indices := partitionTriples R K G
  let B (x : X) := subJobs J f (g x.1) x.2.1 x.2.2
  let law (x : X) := leafLaw cp ℓ C₁ c₁ κ q J.length (B x)
  let sep (x : X) : Prop := ((earlyOccurrences σ f x.2.1 (dPrime κ q)).filter
    (fun j => g x.1 j = x.2.2)).card ≤ 1
  let good (x : X) : Set Y := {L | sep x → L ∈ bucketGood ℓ C₁ c₁ J.length κ q
    (Finset.univ.filter fun j => f j = x.2.1 ∧ g x.1 j = x.2.2) J.get σ}
  let taggedGood (x : X) : Set (X × Y) := {p | p.1 = x ∧ p.2 ∈ good x}
  let taggedLaw (x : X) := (law x).map (Prod.mk x)
  let q₀ := failQ0 κ q J.length
  let Δ : ℝ≥0∞ := ENNReal.ofReal (q₀ : ℝ)
  let δ := bucketError ℓ C₁ c₁ J.length κ q
  let E : Set (Set (Fin d → ℚ)) :=
    {S | ¬ ∃ x ∈ S, ∀ i, |(x i : ℝ) - partialProfile (jobsOf J) σ i| ≤ (K : ℝ) * G * δ i}
  intro K' R' G' g' draws output
  change ((indices.mapM taggedLaw).map output).toOuterMeasure E ≤ ENNReal.ofReal ((q : ℝ) / 3)
  have hKr := numK_scale_bounds hadm.1 κ q hadm.2.2.2.2.2.1
  have hK : 0 < K := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hKr.1.trans hKr.2.1))
  have hG : 0 < G := by dsimp [G, numG]; positivity
  have hq := failure_parameter_range κ q J.length hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2 hK
  have hR : 0 < R := by
    by_contra! hn
    have hz : R = 0 := by omega
    have hqp := hq.1
    change 0 < q / (3 * (R : ℚ) * ((K : ℚ) * G + J.length)) at hqp
    rw [hz] at hqp
    norm_num at hqp
  have hlocal (x : X) (hx : x ∈ indices) :
      (taggedLaw x).toOuterMeasure (taggedGood x)ᶜ ≤ (1 + (B x).card : ℝ≥0∞) * Δ := by
    have hxm := partitionTriples_mem hx
    change ((law x).map (Prod.mk x)).toOuterMeasure (taggedGood x)ᶜ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    have heq : Prod.mk x ⁻¹' (taggedGood x)ᶜ = (good x)ᶜ := by
      ext L
      simp [taggedGood]
    rw [heq]
    by_cases hs : sep x
    · have hgood : good x = bucketGood ℓ C₁ c₁ J.length κ q
          (Finset.univ.filter fun j => f j = x.2.1 ∧ g x.1 j = x.2.2) J.get σ := by
        ext L
        simp [good, hs]
      rw [hgood]
      exact leaf_failure_le J C₁ c₁ cp hcp κ q hadm f (g x.1) x.2.1 x.2.2 σ hK hs (hbound _ hxm.2.1)
    · have he : (good x)ᶜ = ∅ := by ext L; simp [good, hs]
      simp [he]
  let Bad : Set (List (X × Y)) := {Ls | ¬ List.Forall₂ (fun x p => p ∈ taggedGood x) indices Ls}
  have hbad : (indices.mapM taggedLaw).toOuterMeasure Bad ≤ ENNReal.ofReal ((q : ℝ) / 3) := by
    refine (indexed_draw_failure_le indices taggedLaw taggedGood
      (fun x => (1 + (B x).card) * Δ) hlocal).trans_eq ?_
    have hcount := subJobs_call_count J f g hf hg
    rw [sum_partitionTriples] at hcount
    rw [show indices = partitionTriples R K G from rfl, sum_partitionTriples]
    simp_rw [← Finset.sum_mul]
    have hcast : (∑ r ∈ Finset.range R, ∑ lv ∈ Finset.range K, ∑ gv ∈ Finset.range G,
        (1 + (B (r, lv, gv)).card : ℝ≥0∞)) = (R * (K * G + J.length) : ℕ) := by
      exact_mod_cast hcount
    rw [hcast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hqcast : (q₀ : ℝ) = (q : ℝ) / (3 * (R : ℝ) * ((K : ℝ) * G + J.length)) := by
      simp [q₀, failQ0, K, G, R, Rat.cast_div, Rat.cast_mul, Rat.cast_add]
    rw [hqcast]
    push_cast
    field_simp
  rw [PMF.toOuterMeasure_map_apply]
  apply le_trans ((indices.mapM taggedLaw).toOuterMeasure.mono ?_) hbad
  intro Ls hLs
  by_contra hbadLs
  have hgood : List.Forall₂ (fun x p => p.1 = x ∧ p.2 ∈ good x) indices Ls := not_not.mp hbadLs
  have r_exists (lv : ℕ) (hlv : lv < K) :
      ∃ r < R, ∀ gv : Fin G, sep (r, lv, gv.val) := hsep ⟨lv, hlv⟩
  let r (lv : ℕ) := if hv : lv < K then (r_exists lv hv).choose else 0
  have hr (lv : ℕ) (hlv : lv < K) : r lv < R ∧ ∀ gv : Fin G, sep (r lv, lv, gv.val) := by
    simpa only [r, dif_pos hlv] using (r_exists lv hlv).choose_spec
  let leaf (r' lv gv : ℕ) : Set (Fin d → ℚ) :=
    (((Ls.find? fun e => e.1 = (r', lv, gv)).map Prod.snd).getD (∅ : Y) : Y)
  have hl (lv : ℕ) (hlv : lv < K) (gv : ℕ) (hgv : gv < G) :
      ∃ x ∈ leaf (r lv) lv gv, ∀ i, |(x i : ℝ) - bucketProfile
        (Finset.univ.filter fun j => f j = lv ∧ g (r lv) j = gv) J.get σ i| ≤ δ i := by
    have hmem : (r lv, lv, gv) ∈ indices := mem_algorithm_triples (hr lv hlv).1 hlv hgv
    obtain ⟨L, hfind, hL⟩ := forall₂_find_tagged_good hgood hmem
    obtain ⟨x, hx, he⟩ := hL ((hr lv hlv).2 ⟨gv, hgv⟩)
    refine ⟨x, ?_, he⟩
    change x ∈ (↑(((Ls.find? fun e => e.1 = (r lv, lv, gv)).map Prod.snd).getD (∅ : Y)) :
      Set (Fin d → ℚ))
    simpa only [hfind, Option.map_some, Option.getD_some, Finset.mem_coe] using hx
  exact hLs (sum_profile_approximation J f (fun lv => g (r lv)) hf
    (fun lv hlv => hg (r lv) (hr lv hlv).1) r (fun lv hlv => (hr lv hlv).1) σ leaf δ hl)


private theorem algorithm1_bucket_error {d a ℓ : ℕ} (J : List ℕ) (C₁ c₁ : ℕ)
    (cp : CPProcedure) (hcp : CPGuarantee d (6 * a) C₁ c₁ cp)
    (κ : Fin d → ℚ) (q : ℚ) (hadm : IsAdmissiblePartial a ℓ J κ q)
    (σ : Fin J.length → Option (Fin d))
    (hbox : partialProfile (jobsOf J) σ ∈ partialBox ℓ κ) :
    ENNReal.ofReal (1 - (q : ℝ)) ≤ (algorithm1 cp ℓ C₁ c₁ J κ q).toOuterMeasure
      {S | ∃ x ∈ S, ∀ i, |(x i : ℝ) - partialProfile (jobsOf J) σ i| ≤
        (numK κ q : ℝ) * numG κ q * bucketError ℓ C₁ c₁ J.length κ q i} := by
  classical
  rcases hadm with ⟨hd, hℓ, hJ, hlen, hmass, hκ, hq₀, hq₁⟩
  have hadm : IsAdmissiblePartial a ℓ J κ q := ⟨hd, hℓ, hJ, hlen, hmass, hκ, hq₀, hq₁⟩
  let K := numK κ q
  let R := numR κ q
  let G := numG κ q
  let pf := randomPartition J.length K
  let pg := (List.range R).mapM fun _ => randomPartition J.length G
  let First : Set (Fin J.length → ℕ) := {f | ∀ (i : Fin d) (lv : ℕ), lv < K →
    (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
      if i.val < dPrime κ q then 6 * Real.logb 2 ((K : ℝ) / ((q : ℝ) / (3 * d)))
        else 2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / K)}
  let separates (f g : Fin J.length → ℕ) (lv : Fin K) : Prop :=
    ∀ gv : Fin G, ((earlyOccurrences σ f lv.val (dPrime κ q)).filter fun j => g j = gv.val).card ≤ 1
  let Second (f : Fin J.length → ℕ) : Set (List (Fin J.length → ℕ)) :=
    {gs | ∀ lv : Fin K, ∃ g ∈ gs, separates f g lv}
  let E : Set (Set (Fin d → ℚ)) := {S | ∃ x ∈ S, ∀ i, |(x i : ℝ) -
    partialProfile (jobsOf J) σ i| ≤ (K : ℝ) * G * bucketError ℓ C₁ c₁ J.length κ q i}
  let out (f : Fin J.length → ℕ) (gs : List (Fin J.length → ℕ)) : PMF (Set (Fin d → ℚ)) :=
    ((partitionTriples R K G).mapM fun x =>
      (leafLaw cp ℓ C₁ c₁ κ q J.length (subJobs J f (gs.getD x.1 fun _ => 0) x.2.1 x.2.2)).map
        fun L => (x, L)).map fun leaves =>
      let leaf := fun r lv gv => ((leaves.find? fun e => e.1 = (r, lv, gv)).map Prod.snd).getD
        (∅ : Finset (Fin d → ℚ))
      ∑ lv ∈ Finset.range K, ⋃ r ∈ Finset.range R,
        ∑ gv ∈ Finset.range G, (leaf r lv gv : Set (Fin d → ℚ))
  have hqr₀ : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hqr₁ : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁.le
  have hthird₀ : (0 : ℝ) ≤ (q : ℝ) / 3 := by positivity
  have hthird₁ : (q : ℝ) / 3 ≤ 1 := by linarith
  let Δ := ENNReal.ofReal ((q : ℝ) / 3)
  have hKr := numK_scale_bounds hd κ q hκ
  have hK : 0 < K := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hKr.1.trans hKr.2.1))
  have hG : 0 < G := by dsimp [G, numG]; positivity
  have hfirst : pf.toOuterMeasure Firstᶜ ≤ Δ :=
    outcome_measure_complement_le_of_success pf First _ hthird₀ hthird₁
      (first_layer_concentration hd J κ q hJ hκ hq₀ hq₁ σ hbox)
  have hsecond (f : Fin J.length → ℕ) (hf : f ∈ First) : pg.toOuterMeasure (Second f)ᶜ ≤ Δ := by
    apply outcome_measure_complement_le_of_success pg (Second f) _ hthird₀ hthird₁
    apply second_layer_given_first hd κ q hq₀ hq₁ hK σ f
    intro i lv hi hlv
    have hh := hf i lv hlv
    rw [if_pos hi] at hh
    convert hh using 3
    rw [div_div_eq_mul_div]
    ring
  have hleaf (f : Fin J.length → ℕ) (hfs : f ∈ pf.support) (hf : f ∈ First)
      (gs : List (Fin J.length → ℕ)) (hgs : gs ∈ pg.support) (hs : gs ∈ Second f) :
      (out f gs).toOuterMeasure Eᶜ ≤ Δ := by
    have hlen := length_of_partition_draws hgs
    have hvalid (r : ℕ) (hr : r < R) : gs.getD r (fun _ => 0) ∈ (randomPartition J.length G).support := by
      have hr' : r < gs.length := hlen.symm ▸ hr
      apply partition_draws_supported hgs
      rw [List.getD_eq_getElem gs (fun _ => 0) hr']
      exact List.getElem_mem hr'
    have hbound (lv : ℕ) (hlv : lv < K) (i : Fin d) (hi : dPrime κ q ≤ i.val) :=
      (show (((Finset.univ.filter fun j => σ j = some i).filter fun j => f j = lv).card : ℝ) ≤
        2 * (((2 * (d : ℝ) + 1) / (2 * d)) * (κ i : ℝ) / K) from by
          simpa only [if_neg (not_lt.mpr hi)] using hf i lv hlv)
    exact outcome_of_leaf_draws J C₁ c₁ cp hcp κ q hadm σ f gs
      (partition_labels_bounded hK hfs) (fun r hr => partition_labels_bounded hG (hvalid r hr))
      (fun lv => choose_repetition_index hlen {g | separates f g lv} (hs lv)) hbound
  change ENNReal.ofReal (1 - (q : ℝ)) ≤ (pf.bind fun f => pg.bind (out f)).toOuterMeasure E
  apply outcome_measure_success_of_complement_le _ E _ hqr₀.le hqr₁
  calc
    _ ≤ Δ + (Δ + Δ) := by
      refine bound_bad_outputs_of_bind_on_support pf _ Firstᶜ Eᶜ _ _ hfirst (fun f hfs hf => ?_)
      have hf' : f ∈ First := not_not.mp hf
      exact bound_bad_outputs_of_bind_on_support pg (out f) (Second f)ᶜ Eᶜ _ _ (hsecond f hf')
        (fun gs hgs hs => hleaf f hfs hf' gs hgs (not_not.mp hs))
    _ = _ := by
      dsimp [Δ]
      rw [← ENNReal.ofReal_add hthird₀ hthird₀, ← ENNReal.ofReal_add hthird₀ (add_nonneg hthird₀ hthird₀)]
      congr 1
      ring


private theorem logb_two_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx

private theorem logb_two_le_linear {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb]
  apply (div_le_iff₀ (by linarith : 0 < Real.log (2 : ℝ))).mpr
  have hx₀ : 0 < x := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * x)
  linarith [Real.log_le_sub_one_of_pos hx₀]

set_option maxHeartbeats 1500000 in
private theorem oracle_denominator_estimates (d a : ℕ) (hd : 1 ≤ d) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n ℓ : ℕ) (κ : Fin d → ℚ) (q : ℚ),
      KappaAdmissible a ℓ κ → 0 < q → q < 1 →
      let N := Real.logb 2 ((n : ℝ) + 2)
      let U := Real.logb 2 (2 / epsOf ℓ)
      let Q := Real.logb 2 (2 / (q : ℝ))
      let P := N * U * Q
      1 ≤ P ∧ N ≤ P ∧ U ≤ P ∧ Q ≤ P ∧ 0 < numK κ q ∧
        (numR κ q : ℝ) ≤ A * P ∧ (numG κ q : ℝ) ≤ A * P ^ 2 ∧
        Real.logb 2 (numK κ q : ℝ) ≤ A * P := by
  let ak : ℝ := 3 * ((a : ℝ) + 1)
  let ad : ℝ := 3 * (d : ℝ)
  let b : ℝ := Real.logb 2 (4 / 3)
  let Am : ℝ := Real.logb 2 ak + Real.logb 2 ad + 2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hak : 0 < ak := by dsimp [ak]; positivity
  have had : 0 < ad := by dsimp [ad]; positivity
  have hAm : 1 ≤ Am := by
    have h₁ : 0 ≤ Real.logb 2 ak := Real.logb_nonneg (by norm_num) (by
      unfold ak
      have h : (0 : ℝ) ≤ a := by positivity
      linarith)
    have h₂ : 0 ≤ Real.logb 2 ad := Real.logb_nonneg (by norm_num) (by
      unfold ad
      linarith)
    dsimp [Am]
    linarith
  have hb : 0 < b := by
    exact Real.logb_pos (by norm_num) (by norm_num)
  let Ar := Am / b + 1
  let Ag := 2 * (6 * (d : ℝ) * Am + 1) ^ 2
  let A := Ar + Ag + Am
  have hAr : 0 ≤ Ar := by dsimp [Ar]; positivity
  have hAg : 0 ≤ Ag := by dsimp [Ag]; positivity
  refine ⟨A, by dsimp [A]; linarith, fun n ℓ κ q hκ hq₀ hq₁ => ?_⟩
  intro N U Q P
  have hq : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hq' : (q : ℝ) < 1 := by exact_mod_cast hq₁
  have hn : 1 ≤ N := logb_two_ge_one (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hu' : U = (ℓ : ℝ) + 1 := by
    dsimp [U, epsOf]
    rw [div_inv_eq_mul, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hu : 1 ≤ U := by rw [hu']; exact le_add_of_nonneg_left (Nat.cast_nonneg ℓ)
  have hQ : 1 ≤ Q := logb_two_ge_one ((le_div_iff₀ hq).mpr (by linarith))
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hu) hQ
  have hnP : N ≤ P := (le_mul_of_one_le_right (by linarith) hu).trans
    (le_mul_of_one_le_right (by positivity) hQ)
  have huP : U ≤ P := (le_mul_of_one_le_left (by linarith) hn).trans
    (le_mul_of_one_le_right (by positivity) hQ)
  have hQP : Q ≤ P := le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hn hu)
  let K := numK κ q
  let m : ℝ := kap κ (dPrime κ q)
  have hKscale := numK_scale_bounds hd κ q hκ
  have hK₁ : (1 : ℝ) ≤ K := hKscale.1.trans hKscale.2.1
  have hK₀ : (0 : ℝ) < K := by linarith
  have hprime := dPrime_bounds hd κ q
  have hm : 1 ≤ m ∧ m ≤ (a : ℝ) * 2 ^ ℓ := by
    have hin : dPrime κ q - 1 < d := by omega
    dsimp [m]
    rw [kap, dif_pos ⟨by omega, hprime.1⟩]
    obtain ⟨hlo, hhi⟩ := hκ.2 ⟨dPrime κ q - 1, hin⟩
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hd₀ : (0 : ℝ) < d := by linarith
  have hK : (K : ℝ) ≤ ak * 2 ^ ℓ := calc
    _ ≤ 2 * ((2 * (d : ℝ) + 1) * m / (2 * d)) := hKscale.2.2
    _ ≤ 3 * m := by
      have hh : (2 * ((2 * (d : ℝ) + 1) * m / (2 * d))) =
          (2 * (2 * (d : ℝ) + 1) * m) / (2 * d) := by ring
      rw [hh]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mpr
      nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) - 1 by linarith) (show 0 ≤ m by linarith [hm.1])]
    _ ≤ _ := by
      dsimp [ak]
      nlinarith [hm.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ]
  have hlogK : Real.logb 2 (K : ℝ) ≤ Real.logb 2 ak + (ℓ : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hK₀ hK
    rwa [Real.logb_mul hak.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  let H := Real.logb 2 (ad * (K : ℝ) / (q : ℝ))
  have hqlog : Q = 1 - Real.logb 2 (q : ℝ) := by
    dsimp [Q]
    rw [Real.logb_div (by norm_num) hq.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hH : H ≤ Am * P := by
    have he : H = Real.logb 2 ad + Real.logb 2 (K : ℝ) - Real.logb 2 (q : ℝ) := by
      dsimp [H]
      rw [Real.logb_div (mul_ne_zero had.ne' hK₀.ne') hq.ne', Real.logb_mul had.ne' hK₀.ne']
    have hA₀ : 0 ≤ Real.logb 2 ak + Real.logb 2 ad := by
      have h₁ : 0 ≤ Real.logb 2 ak := Real.logb_nonneg (by norm_num) (by
        dsimp [ak]
        have hh : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        linarith)
      have h₂ : 0 ≤ Real.logb 2 ad := Real.logb_nonneg (by norm_num) (by dsimp [ad]; linarith)
      linarith
    have hA := le_mul_of_one_le_right hA₀ hP
    rw [he]
    dsimp [Am]
    linarith
  have hx₀ : (0 : ℝ) < 3 * (K : ℝ) / (q : ℝ) := by positivity
  have hx₁ : (1 : ℝ) ≤ 3 * (K : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hq).mpr (by linarith)
  have hlogR : Real.logb 2 (3 * (K : ℝ) / (q : ℝ)) ≤ H :=
    Real.logb_le_logb_of_le (by norm_num) hx₀
      (div_le_div_of_nonneg_right (by dsimp [ad]; nlinarith) hq.le)
  have hchange : Real.logb (4 / 3) (3 * (K : ℝ) / (q : ℝ)) =
      Real.logb 2 (3 * (K : ℝ) / (q : ℝ)) / b := by
    have hb₀ : Real.log (4 / 3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have htwo : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    unfold b Real.logb
    field_simp
  have hR : (numR κ q : ℝ) ≤ Ar * P := by
    have hceil := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 4 / 3) hx₁)
    change (numR κ q : ℝ) < Real.logb (4 / 3) (3 * (K : ℝ) / (q : ℝ)) + 1 at hceil
    rw [hchange] at hceil
    have hD := div_le_div_of_nonneg_right (hlogR.trans hH) hb.le
    dsimp [Ar]
    calc
      _ ≤ Am * P / b + 1 := by linarith
      _ ≤ _ := by
        have he : (Am / b + 1) * P = Am * P / b + P := by ring
        rw [he]
        exact add_le_add le_rfl hP
  have hγ : gammaPar κ q = 6 * (d : ℝ) * H := rfl
  have hH₁ : 1 ≤ H := logb_two_ge_one ((le_div_iff₀ hq).mpr (by dsimp [ad]; nlinarith))
  let z := ⌈gammaPar κ q⌉₊
  have hz₀ : 1 ≤ z := by
    have h := Nat.le_ceil (gammaPar κ q)
    have hγ₁ : 1 ≤ gammaPar κ q := by rw [hγ]; nlinarith
    exact_mod_cast hγ₁.trans h
  have hz : (z : ℝ) ≤ (6 * (d : ℝ) * Am + 1) * P := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ gammaPar κ q by rw [hγ]; positivity)
    have hm := mul_le_mul_of_nonneg_left hH (show 0 ≤ 6 * (d : ℝ) by positivity)
    rw [hγ] at hceil
    change (z : ℝ) < 6 * (d : ℝ) * H + 1 at hceil
    calc
      _ ≤ 6 * (d : ℝ) * (Am * P) + 1 := by linarith
      _ ≤ _ := by nlinarith
  have hG' : numG κ q ≤ 2 * z ^ 2 := by
    change 2 ^ Nat.clog 2 (z ^ 2) ≤ 2 * z ^ 2
    cases h : Nat.clog 2 (z ^ 2) with
    | zero =>
      have hz' : 1 ≤ z ^ 2 := one_le_pow₀ hz₀
      simp only [pow_zero]
      omega
    | succ j =>
      have hj : j < Nat.clog 2 (z ^ 2) := by omega
      have hp := Nat.pow_lt_of_lt_clog hj
      rw [pow_succ]
      omega
  have hG : (numG κ q : ℝ) ≤ Ag * P ^ 2 := calc
    _ ≤ 2 * (z : ℝ) ^ 2 := by exact_mod_cast hG'
    _ ≤ 2 * ((6 * (d : ℝ) * Am + 1) * P) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg z) hz 2) (by norm_num)
    _ = _ := by dsimp [Ag]; ring
  have hlogK' : Real.logb 2 (K : ℝ) ≤ Am * P := by
    have he : Real.logb 2 (K : ℝ) ≤ H := by
      apply Real.logb_le_logb_of_le (by norm_num) hK₀
      apply (le_div_iff₀ hq).2
      dsimp [ad]
      nlinarith
    exact he.trans hH
  refine ⟨hP, hnP, huP, hQP, by exact_mod_cast hK₀, ?_, ?_, ?_⟩
  · exact hR.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by linarith))
  · exact hG.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (sq_nonneg P))
  · exact hlogK'.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by linarith))


private theorem oracle_log_bound {d : ℕ} (κ : Fin d → ℚ) (q : ℚ) (n : ℕ)
    (hq₀ : (0 : ℝ) < q) (hq₁ : (q : ℝ) < 1)
    (A P : ℝ) (hA : 1 ≤ A) (hP : 1 ≤ P)
    (hN : Real.logb 2 ((n : ℝ) + 2) ≤ P) (hQ : Real.logb 2 (2 / (q : ℝ)) ≤ P)
    (hK : 0 < numK κ q)
    (hR : (numR κ q : ℝ) ≤ A * P) (hG : (numG κ q : ℝ) ≤ A * P ^ 2)
    (hlogK : Real.logb 2 (numK κ q : ℝ) ≤ A * P) :
    Real.logb 2 (2 / (failQ0 κ q n : ℝ)) ≤ (2 * (6 * A * (A + 1)) + A + 8) * P := by
  let K : ℝ := numK κ q
  let G : ℝ := numG κ q
  let R : ℝ := numR κ q
  let F : ℝ := 6 * A * (A + 1)
  have hK₁ : 1 ≤ K := by
    change (1 : ℝ) ≤ (numK κ q : ℝ)
    exact_mod_cast (show 1 ≤ numK κ q from hK)
  have hK₀ : 0 < K := by linarith
  have hG₀ : 0 ≤ G := by dsimp [G]; positivity
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hP₀ : 0 < P := by linarith
  have hA₀ : 0 < A := by linarith
  have hF : 1 ≤ F := by dsimp [F]; nlinarith
  have hF₀ : 0 < F := by linarith
  have hn : (0 : ℝ) ≤ n := by positivity
  have hG' : G + 1 ≤ (A + 1) * P ^ 2 := by
    have hp : 1 ≤ P ^ 2 := one_le_pow₀ hP
    nlinarith
  have hbound : K * G + n ≤ K * (G + 1) * ((n : ℝ) + 2) := by
    have h₁ : K * G ≤ (K * G) * ((n : ℝ) + 2) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h₂ : (n : ℝ) ≤ K * ((n : ℝ) + 2) := by
      nlinarith [mul_nonneg (show 0 ≤ K - 1 by linarith) (show (0 : ℝ) ≤ n by positivity)]
    linarith
  have hconst : R * (K * G + n) ≤ A * P * (K * ((A + 1) * P ^ 2) * ((n : ℝ) + 2)) := by
    apply mul_le_mul hR _ (by positivity) (by positivity)
    exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' hK₀.le) (by positivity))
  have hcast : (failQ0 κ q n : ℝ) = (q : ℝ) / (3 * R * (K * G + n)) := by
    simp [failQ0, K, G, R, Rat.cast_div, Rat.cast_mul, Rat.cast_add]
  have hpos : 0 < failQ0 κ q n := (failure_parameter_range κ q n
    (by exact_mod_cast hq₀) (by exact_mod_cast hq₁) hK).1
  have hposR : (0 : ℝ) < failQ0 κ q n := by exact_mod_cast hpos
  have harg : 2 / (failQ0 κ q n : ℝ) ≤ F * K * ((n : ℝ) + 2) * P ^ 3 / (q : ℝ) := by
    rw [hcast, div_div_eq_mul_div, div_le_div_iff_of_pos_right hq₀]
    dsimp [F]
    linarith [mul_le_mul_of_nonneg_left hconst (by norm_num : (0 : ℝ) ≤ 6)]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < 2 / (failQ0 κ q n : ℝ)) harg
  rw [Real.logb_div (by positivity) hq₀.ne',
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul hF₀.ne' hK₀.ne', Real.logb_pow] at hlog
  have hFlog : Real.logb 2 F ≤ 2 * F * P :=
    (logb_two_le_linear hF).trans (le_mul_of_one_le_right (by positivity) hP)
  have hPlog := logb_two_le_linear hP
  have hqlog : -Real.logb 2 (q : ℝ) ≤ P := by
    rw [Real.logb_div (by norm_num) hq₀.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hQ
    linarith
  change Real.logb 2 (2 / (failQ0 κ q n : ℝ)) ≤ (2 * F + A + 8) * P
  linarith [hlogK]

private theorem algorithm1_error_scale (d a C₁ c₁ : ℕ) (hd : 1 ≤ d) :
    ∃ C c : ℕ, ∀ (n ℓ : ℕ) (κ : Fin d → ℚ) (q : ℚ),
      KappaAdmissible a ℓ κ → 0 < q → q < 1 → ∀ i : Fin d,
      (numK κ q : ℝ) * numG κ q * bucketError ℓ C₁ c₁ n κ q i ≤
        C * (κ i : ℝ) * polylog3 n (epsOf ℓ) q c := by
  obtain ⟨A, hA, ha⟩ := oracle_denominator_estimates d a hd
  let D := 2 * (6 * A * (A + 1)) + A + 8
  let M := ((4 * (d : ℝ) + 2) / d) * C₁ * A * D ^ c₁
  refine ⟨⌈M⌉₊, 2 * c₁ + 2, fun n ℓ κ q hκ hq₀ hq₁ i => ?_⟩
  let N := Real.logb 2 ((n : ℝ) + 2)
  let U := Real.logb 2 (2 / epsOf ℓ)
  let Q := Real.logb 2 (2 / (q : ℝ))
  let P := N * U * Q
  let K : ℝ := numK κ q
  let G : ℝ := numG κ q
  let u : ℝ := uTarget ℓ κ q (i.val + 1)
  let q₀ := failQ0 κ q n
  let k : ℝ := κ i
  obtain ⟨hP, hN, hU, hQ, hK, hR, hG, hKl⟩ := ha n ℓ κ q hκ hq₀ hq₁
  have hK₀ : 0 < K := by
    change (0 : ℝ) < (numK κ q : ℝ)
    exact_mod_cast hK
  have hKne : K ≠ 0 := hK₀.ne'
  have hi₁ : (1 : ℚ) ≤ κ i := (hκ.2 i).1
  have hk : 0 ≤ k := by
    change (0 : ℝ) ≤ (κ i : ℝ)
    exact_mod_cast (show (0 : ℚ) ≤ κ i by linarith)
  have hP₀ : 0 < P := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hq := failure_parameter_range κ q n hq₀ hq₁ hK
  have hq₀R : 0 < (q₀ : ℝ) := by exact_mod_cast hq.1
  have hq₁R : (q₀ : ℝ) < 1 := by exact_mod_cast hq.2
  have hL : Real.logb 2 (2 / (q₀ : ℝ)) ≤ D * P :=
    oracle_log_bound κ q n (by exact_mod_cast hq₀) (by exact_mod_cast hq₁) A P hA hP hN hQ hK hR hG hKl
  have hNN : 1 ≤ N := logb_two_ge_one (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hUU : 1 ≤ U := by
    apply logb_two_ge_one
    rw [show 2 / epsOf ℓ = 2 * (2 : ℝ) ^ ℓ by simp [epsOf]]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have hQQ : 1 ≤ Q := logb_two_ge_one ((le_div_iff₀ (by exact_mod_cast hq₀ : (0 : ℝ) < q)).mpr
    (by have hqr : (q : ℝ) < 1 := by exact_mod_cast hq₁
        linarith))
  have hL₀ : 0 ≤ Real.logb 2 (2 / (q₀ : ℝ)) := by
    exact (logb_two_ge_one ((le_div_iff₀ hq₀R).mpr (by linarith))).trans' zero_le_one
  have hPoly : polylog3 n (epsOf ℓ) q₀ c₁ ≤ D ^ c₁ * P ^ (2 * c₁) := by
    change (N * U * Real.logb 2 (2 / (q₀ : ℝ))) ^ c₁ ≤ _
    have hNu : N * U ≤ P := le_mul_of_one_le_right
      (mul_nonneg (by linarith) (by linarith)) hQQ
    have hproduct : N * U * Real.logb 2 (2 / (q₀ : ℝ)) ≤ D * P ^ 2 := calc
      _ ≤ P * (D * P) := mul_le_mul hNu hL hL₀ hP₀.le
      _ = _ := by ring
    calc
      _ ≤ (D * P ^ 2) ^ c₁ :=
        pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith : 0 ≤ N) (by linarith : 0 ≤ U)) hL₀)
          hproduct c₁
      _ = _ := by rw [mul_pow, pow_mul]
  have hPoly₀ := polylog3_eps_nonneg n ℓ c₁ (q₀ : ℝ) hq₀R hq₁R.le
  have hC : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil _
  let α : ℝ := (4 * (d : ℝ) + 2) / d
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hcancel : K * epsOf ℓ * u = α * k := by
    dsimp [u, uTarget, α, k, epsOf]
    rw [kap_at_index κ i]
    push_cast
    change K * (2 ^ ℓ)⁻¹ * ((4 * (d : ℝ) + 2) * (κ i : ℝ) * 2 ^ ℓ / (d * K)) =
      ((4 * (d : ℝ) + 2) / d) * (κ i : ℝ)
    field_simp
  by_cases hi : i.val < dPrime κ q
  · rw [bucketError, if_pos hi, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hk)
      (polylog3_eps_nonneg n ℓ (2 * c₁ + 2) (q : ℝ) (by exact_mod_cast hq₀) (by exact_mod_cast hq₁.le))
  · rw [bucketError, if_neg hi]
    change K * G * ((C₁ : ℝ) * epsOf ℓ * u * polylog3 n (epsOf ℓ) q₀ c₁) ≤
      (⌈M⌉₊ : ℝ) * k * P ^ (2 * c₁ + 2)
    have heq : K * G * ((C₁ : ℝ) * epsOf ℓ * u * polylog3 n (epsOf ℓ) q₀ c₁) =
        α * k * C₁ * (G * polylog3 n (epsOf ℓ) q₀ c₁) := by
      rw [← hcancel]
      ring
    rw [heq]
    calc
      _ ≤ α * k * C₁ * (A * P ^ 2 * (D ^ c₁ * P ^ (2 * c₁))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hG hPoly hPoly₀ (by positivity)) (by positivity)
      _ = M * (k * P ^ (2 * c₁ + 2)) := by
        dsimp [M, α]
        rw [pow_add]
        ring
      _ ≤ _ := by
        calc
          M * (k * P ^ (2 * c₁ + 2)) ≤ (⌈M⌉₊ : ℝ) * (k * P ^ (2 * c₁ + 2)) :=
            mul_le_mul_of_nonneg_right hC (mul_nonneg hk (pow_nonneg hP₀.le _))
          _ = _ := by ring

end RelatedSchedFPTAS796.Main

open RelatedSchedFPTAS796.Main

theorem solution (d : ℕ) (hd : 1 ≤ d) (a : ℕ) : ∃ a' : ℕ, ∀ C₁ c₁ : ℕ, ∃ C c : ℕ,
    ∀ cp : CPProcedure,
      (∀ (ℓ k : ℕ) (B : Multiset ℕ) (t : Fin k → ℚ) (q₀ : ℚ), 1 ≤ k → k ≤ d → B ≠ 0 →
        IsAdmissibleComplete a' ℓ B.toList t q₀ →
        (cp ℓ k B t q₀).toOuterMeasure
          {T | ¬ ApproxAdd (workProfiles k (jobsOf B.toList))
            ((fun x i => (x i : ℝ)) '' (T : Set (Fin k → ℚ))) (Set.Icc 0 (fun i => (t i : ℝ)))
            (cpError ℓ C₁ c₁ B t q₀)} ≤ ENNReal.ofReal q₀) →
      ∀ (ℓ : ℕ) (J : List ℕ) (κ : Fin d → ℚ) (q : ℚ), IsAdmissiblePartial a ℓ J κ q →
        ∀ s ∈ partialProfiles d (jobsOf J) ∩ partialBox ℓ κ,
          ENNReal.ofReal (1 - q) ≤ (algorithm1 cp ℓ C₁ c₁ J κ q).toOuterMeasure
            {S | ∃ s' ∈ S, ∀ i, |(s' i : ℝ) - s i| ≤
              C * (κ i : ℝ) * polylog3 J.length (epsOf ℓ) q c} := by
  refine ⟨6 * a, fun C₁ c₁ => ?_⟩
  obtain ⟨C, c, hC⟩ := algorithm1_error_scale d a C₁ c₁ hd
  refine ⟨C, c, fun cp hcp ℓ J κ q hadm s hs => ?_⟩
  obtain ⟨σ, rfl⟩ := hs.1
  have h := algorithm1_bucket_error J C₁ c₁ cp hcp κ q hadm σ hs.2
  refine h.trans ((algorithm1 cp ℓ C₁ c₁ J κ q).toOuterMeasure.mono ?_)
  rintro S ⟨s', hs', he⟩
  exact ⟨s', hs', fun i => (he i).trans (hC J.length ℓ κ q
    hadm.2.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2 i)⟩

#print axioms solution
