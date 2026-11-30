-- Prove2me | solution 1 for FranklKupavskii2022.EMC.cross_dependent_weighted_bound_large_x
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:53.95368+00:00
-- url     : https://prove2.me/submissions/2e9e653a-cb60-45da-9387-f3cc58c4a38c

import Mathlib
import Definitions.hex_95.hex_2c.Def_FranklKupavskii2022_EMC_tMatchings
import Definitions.hex_92.hex_eb.Def_FranklKupavskii2022_EMC_CrossDependent
import Definitions.hex_6b.hex_cc.Def_FranklKupavskii2022_EMC_Nested
import Theorems.hex_0d.hex_07.Thm_FranklKupavskii2022_EMC_fixed_matching_bound
import Theorems.hex_fa.hex_73.Thm_FranklKupavskii2022_EMC_indicator_covariance_bound

namespace FranklKupavskii2022.EMC.L15Ex
open Finset
set_option maxHeartbeats 1000000

theorem mem_matching {m l t : ℕ} (B : Fin t → Finset ℕ) :
    B ∈ tMatchings m l t ↔
      (∀ i, B i ⊆ Icc 1 m ∧ (B i).card = l) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  simp [tMatchings,mem_powersetCard]

def blocks (l t : ℕ) (i : Fin t) : Finset ℕ := Icc (i.val*l+1) ((i.val+1)*l)

theorem blocks_mem (m l t : ℕ) (hm : t*l ≤ m) : blocks l t ∈ tMatchings m l t := by
  rw [mem_matching]
  constructor
  · intro i
    constructor
    · intro x hx
      simp only [blocks,mem_Icc] at hx ⊢
      have hi : (i.val+1)*l ≤ t*l := Nat.mul_le_mul_right l (by omega)
      omega
    · simp only [blocks,Nat.card_Icc,Nat.add_mul,one_mul]
      omega
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    simp only [blocks,mem_Icc] at hxi hxj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h|h
    · have hi : (i.val+1)*l ≤ j.val*l := Nat.mul_le_mul_right l h
      omega
    · have hj : (j.val+1)*l ≤ i.val*l := Nat.mul_le_mul_right l h
      omega

theorem matching_nonempty (m l t : ℕ) (hm : t*l ≤ m) : (tMatchings m l t).Nonempty :=
  ⟨blocks l t,blocks_mem m l t hm⟩

theorem reindex_mem {m l t : ℕ} (e : Equiv.Perm (Fin t))
    {B : Fin t → Finset ℕ} (hB : B ∈ tMatchings m l t) :
    (fun i => B (e i)) ∈ tMatchings m l t := by
  rw [mem_matching] at hB ⊢
  exact ⟨fun i => hB.1 (e i),fun i j hij => hB.2 (e i) (e j) (fun h => hij (e.injective h))⟩

theorem sum_reindex (m l t : ℕ) (e : Equiv.Perm (Fin t))
    (X : (Fin t → Finset ℕ) → ℝ) :
    (∑ B ∈ tMatchings m l t, X (fun i => B (e i))) = ∑ B ∈ tMatchings m l t, X B := by
  apply sum_bij (fun B _ i => B (e i))
  · intro B hB
    exact reindex_mem e hB
  · intro B hB C hC h
    funext i
    have h' := congrFun h (e.symm i)
    simpa using h'
  · intro B hB
    refine ⟨fun i => B (e.symm i),reindex_mem e.symm hB,?_⟩
    funext i
    simp
  · intros
    rfl

theorem avg_reindex (m l t : ℕ) (e : Equiv.Perm (Fin t))
    (X : (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => X (fun i => B (e i))) = avg m l t X := by
  simp only [avg,sum_reindex]

theorem avg_indicator_eq (m l t : ℕ) (G : Finset (Finset ℕ)) (i j : Fin t) :
    avg m l t (etaI G i) = avg m l t (etaI G j) := by
  change avg m l t (fun B => if B i ∈ G then (1:ℝ) else 0) =
    avg m l t (fun B => if B j ∈ G then (1:ℝ) else 0)
  have h := avg_reindex m l t (Equiv.swap i j) (fun B => if B i ∈ G then (1:ℝ) else 0)
  simpa only [Equiv.swap_apply_left] using h.symm

end FranklKupavskii2022.EMC.L15Ex

namespace FranklKupavskii2022.EMC.L15Ex
open Finset
set_option maxHeartbeats 1000000

theorem avg_add (m l t : ℕ) (X Y : (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => X B+Y B) = avg m l t X+avg m l t Y := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_sub (m l t : ℕ) (X Y : (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => X B-Y B) = avg m l t X-avg m l t Y := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem avg_smul (m l t : ℕ) (c : ℝ) (X : (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => c*X B) = c*avg m l t X := by
  simp only [avg,← mul_sum,mul_div_assoc]

theorem avg_const (m l t : ℕ) (hm : t*l ≤ m) (c : ℝ) :
    avg m l t (fun _ => c) = c := by
  have hn : (tMatchings m l t).card ≠ 0 := ne_of_gt (card_pos.mpr (matching_nonempty m l t hm))
  simp [avg,hn]

theorem avg_nonneg (m l t : ℕ) (X : (Fin t → Finset ℕ) → ℝ)
    (hX : ∀ B ∈ tMatchings m l t, 0 ≤ X B) : 0 ≤ avg m l t X := by
  exact div_nonneg (sum_nonneg hX) (Nat.cast_nonneg _)

theorem avg_mono (m l t : ℕ) (X Y : (Fin t → Finset ℕ) → ℝ)
    (h : ∀ B ∈ tMatchings m l t, X B ≤ Y B) : avg m l t X ≤ avg m l t Y := by
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_sum {ι : Type*} [Fintype ι] (m l t : ℕ)
    (X : ι → (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => ∑ i, X i B) = ∑ i, avg m l t (X i) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem centered_square (m l t : ℕ) (hm : t*l ≤ m) (X : (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => (X B-avg m l t X)^2) = cov m l t X X := by
  have he (B) : (X B-avg m l t X)^2 = X B*X B - (2*avg m l t X)*X B + (avg m l t X)^2 := by ring
  simp_rw [he]
  rw [avg_add,avg_sub,avg_smul,avg_const m l t hm]
  unfold cov
  ring

theorem cov_self_nonneg (m l t : ℕ) (hm : t*l ≤ m) (X : (Fin t → Finset ℕ) → ℝ) :
    0 ≤ cov m l t X X := by
  rw [← centered_square m l t hm]
  exact avg_nonneg m l t _ (fun B _ => sq_nonneg _)

theorem cov_comm (m l t : ℕ) (X Y : (Fin t → Finset ℕ) → ℝ) :
    cov m l t X Y = cov m l t Y X := by
  simp only [cov,mul_comm]

theorem cov_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (m l t : ℕ)
    (X : ι → (Fin t → Finset ℕ) → ℝ) (Y : κ → (Fin t → Finset ℕ) → ℝ) :
    cov m l t (fun B => ∑ i, X i B) (fun B => ∑ j, Y j B) =
      ∑ i, ∑ j, cov m l t (X i) (Y j) := by
  simp only [cov,sum_mul,mul_sum,avg_sum,sum_sub_distrib]
  congr 1 <;> exact sum_comm

theorem indicator_variance (m l t : ℕ) (G : Finset (Finset ℕ)) (i : Fin t) :
    cov m l t (etaI G i) (etaI G i) =
      avg m l t (etaI G i)*(1-avg m l t (etaI G i)) := by
  have he (B) : etaI G i B*etaI G i B = etaI G i B := by
    unfold etaI; split_ifs <;> norm_num
  simp only [cov,he]
  ring

theorem indicator_bounds (m l t : ℕ) (hm : t*l ≤ m) (G : Finset (Finset ℕ)) (i : Fin t) :
    0 ≤ avg m l t (etaI G i) ∧ avg m l t (etaI G i) ≤ 1 := by
  constructor
  · exact avg_nonneg m l t _ (by intros; unfold etaI; split_ifs <;> norm_num)
  · rw [← avg_const m l t hm 1]
    exact avg_mono m l t _ _ (by intros; unfold etaI; split_ifs <;> norm_num)

theorem eta_sum {t : ℕ} (G : Finset (Finset ℕ)) (B : Fin t → Finset ℕ) :
    (eta G B : ℝ) = ∑ i, etaI G i B := by
  classical
  unfold eta etaI
  rw [card_filter]
  simp only [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> norm_num

theorem avg_eta (m l t : ℕ) (G : Finset (Finset ℕ)) (i : Fin t) :
    avg m l t (fun B => (eta G B : ℝ)) = (t:ℝ)*avg m l t (etaI G i) := by
  simp_rw [eta_sum,avg_sum]
  calc
    _ = ∑ _j : Fin t, avg m l t (etaI G i) :=
      sum_congr rfl (fun j _ => avg_indicator_eq m l t G j i)
    _ = _ := by simp

end FranklKupavskii2022.EMC.L15Ex

namespace FranklKupavskii2022.EMC.L15Ex
open Finset
set_option maxHeartbeats 1000000

theorem pair_permutation {α : Type*} [DecidableEq α] (i j k r : α)
    (hij : i ≠ j) (hkr : k ≠ r) : ∃ e : Equiv.Perm α, e i = k ∧ e j = r := by
  let s := Equiv.swap i k
  have hsi : s i = k := Equiv.swap_apply_left i k
  have hsj : s j ≠ k := by
    intro h
    have : s j = s i := h.trans hsi.symm
    exact hij (s.injective this).symm
  refine ⟨s.trans (Equiv.swap (s j) r),?_,?_⟩
  · change Equiv.swap (s j) r (s i) = k
    rw [hsi]
    exact Equiv.swap_apply_of_ne_of_ne hsj.symm hkr
  · exact Equiv.swap_apply_left (s j) r

theorem cov_indicator_eq (m l t : ℕ) (G : Finset (Finset ℕ))
    (i j k r : Fin t) (hij : i ≠ j) (hkr : k ≠ r) :
    cov m l t (etaI G i) (etaI G j) = cov m l t (etaI G k) (etaI G r) := by
  obtain ⟨e,hi,hj⟩ := pair_permutation i j k r hij hkr
  have h := avg_reindex m l t e (fun B => etaI G i B*etaI G j B)
  have he : (fun B => etaI G i (fun a => B (e a))*etaI G j (fun a => B (e a))) =
      (fun B => etaI G k B*etaI G r B) := by
    funext B
    dsimp only [etaI]
    simp only [hi,hj]
  rw [he] at h
  unfold cov
  rw [h,avg_indicator_eq m l t G k i,avg_indicator_eq m l t G r j]

theorem variance_eta (m l t : ℕ) (G : Finset (Finset ℕ))
    (i j : Fin t) (hij : i ≠ j) :
    cov m l t (fun B => (eta G B : ℝ)) (fun B => (eta G B : ℝ)) =
      (t:ℝ)*(avg m l t (etaI G i)*(1-avg m l t (etaI G i))) +
      (t:ℝ)*((t:ℝ)-1)*cov m l t (etaI G i) (etaI G j) := by
  classical
  simp_rw [eta_sum]
  rw [cov_sum]
  have hc (a b : Fin t) : cov m l t (etaI G a) (etaI G b) =
      if a=b then avg m l t (etaI G i)*(1-avg m l t (etaI G i))
      else cov m l t (etaI G i) (etaI G j) := by
    by_cases hab : a=b
    · subst b
      simp only [ite_true,indicator_variance,avg_indicator_eq m l t G a i]
    · rw [if_neg hab]
      exact cov_indicator_eq m l t G a b i j hab hij
  have hreplace : (∑ a : Fin t, ∑ b : Fin t, cov m l t (etaI G a) (etaI G b)) =
      ∑ a : Fin t, ∑ b : Fin t, if a=b then avg m l t (etaI G i)*(1-avg m l t (etaI G i))
        else cov m l t (etaI G i) (etaI G j) := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    exact hc a b
  rw [hreplace]
  have hs (a : Fin t) :
      (∑ b : Fin t, if a=b then avg m l t (etaI G i)*(1-avg m l t (etaI G i))
        else cov m l t (etaI G i) (etaI G j)) =
      avg m l t (etaI G i)*(1-avg m l t (etaI G i)) +
        ((t:ℝ)-1)*cov m l t (etaI G i) (etaI G j) := by
    rw [← add_sum_erase univ _ (mem_univ a)]
    simp only [ite_true]
    have he (b : Fin t) (hb : b ∈ univ.erase a) : a ≠ b := (mem_erase.mp hb).1.symm
    simp only [sum_congr rfl (fun b hb => if_neg (he b hb))]
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1 ≤ t)]
    norm_num
  simp_rw [hs]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem covariance_lower_bound (m l t : ℕ) (hm : t*l ≤ m) (G : Finset (Finset ℕ))
    (i j : Fin t) (hij : i ≠ j) :
    -(avg m l t (etaI G i)*(1-avg m l t (etaI G i)))/((t:ℝ)-1) ≤
      cov m l t (etaI G i) (etaI G j) := by
  have ht : 2 ≤ t := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have hpos : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hden : 0 < (t:ℝ)-1 := by
    have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hv := cov_self_nonneg m l t hm (fun B => (eta G B : ℝ))
  rw [variance_eta m l t G i j hij] at hv
  apply (div_le_iff₀ hden).mpr
  nlinarith

end FranklKupavskii2022.EMC.L15Ex

namespace FranklKupavskii2022.EMC.L15Ex
open Finset
set_option maxHeartbeats 1000000

theorem prob_eq_avg (m l t : ℕ) (P : (Fin t → Finset ℕ) → Prop) [DecidablePred P] :
    prob m l t P = avg m l t (fun B => if P B then (1:ℝ) else 0) := by
  classical
  simp [prob,avg]
  congr 3
  ext B
  simp

theorem finite_chebyshev (m l t : ℕ) (hm : t*l ≤ m)
    (X : (Fin t → Finset ℕ) → ℝ) (T : ℝ) (hT : 0 < T) :
    prob m l t (fun B => T ≤ |X B-avg m l t X|) ≤ cov m l t X X/T^2 := by
  classical
  have hp (B : Fin t → Finset ℕ) :
      T^2*(if T ≤ |X B-avg m l t X| then (1:ℝ) else 0) ≤ (X B-avg m l t X)^2 := by
    by_cases h : T ≤ |X B-avg m l t X|
    · simp only [if_pos h,mul_one]
      simpa only [sq_abs] using (sq_le_sq₀ (le_of_lt hT) (abs_nonneg _)).mpr h
    · simp only [if_neg h,mul_zero]
      exact sq_nonneg _
  have h := avg_mono m l t _ _ (fun B _ => hp B)
  rw [avg_smul,centered_square m l t hm,← prob_eq_avg] at h
  apply (le_div_iff₀ (sq_pos_of_pos hT)).mpr
  nlinarith

theorem variance_bound_of_covariance (m l t : ℕ) (G : Finset (Finset ℕ))
    (i j : Fin t) (hij : i ≠ j)
    (hc : cov m l t (etaI G i) (etaI G j) ≤
      avg m l t (etaI G i)*(1-avg m l t (etaI G i))/((t:ℝ)-1)) :
    cov m l t (fun B => (eta G B : ℝ)) (fun B => (eta G B : ℝ)) ≤
      2*(t:ℝ)*(avg m l t (etaI G i)*(1-avg m l t (etaI G i))) := by
  have ht : 2 ≤ t := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have htr : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hd : 0 < (t:ℝ)-1 := by linarith
  have hc' := (le_div_iff₀ hd).mp hc
  rw [variance_eta m l t G i j hij]
  have hmul := mul_le_mul_of_nonneg_left hc' (show 0 ≤ (t:ℝ) by positivity)
  nlinarith

theorem concentration_of_covariance (m l t : ℕ) (hm : t*l ≤ m)
    (G : Finset (Finset ℕ)) (i j : Fin t) (hij : i ≠ j)
    (hc : cov m l t (etaI G i) (etaI G j) ≤
      avg m l t (etaI G i)*(1-avg m l t (etaI G i))/((t:ℝ)-1))
    (β : ℝ) (hβ : 0 < β) :
    prob m l t (fun B => |(eta G B : ℝ)-(t:ℝ)*avg m l t (etaI G i)| ≥ β*t) ≤
      2*avg m l t (etaI G i)*(1-avg m l t (etaI G i))/(β^2*t) := by
  have ht : 0 < t := Nat.zero_lt_of_lt i.isLt
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have h := finite_chebyshev m l t hm (fun B => (eta G B : ℝ)) (β*t) (mul_pos hβ htr)
  rw [avg_eta m l t G i] at h
  apply h.trans
  calc
    _ ≤ (2*(t:ℝ)*(avg m l t (etaI G i)*(1-avg m l t (etaI G i))))/(β*t)^2 :=
      div_le_div_of_nonneg_right (variance_bound_of_covariance m l t G i j hij hc) (sq_nonneg _)
    _ = _ := by field_simp <;> ring

end FranklKupavskii2022.EMC.L15Ex

namespace FranklKupavskii2022.EMC.L15Ex
open Finset
set_option maxHeartbeats 1000000

theorem ground_permutation {α : Type*} [DecidableEq α] (Y A C : Finset α)
    (hA : A ⊆ Y) (hC : C ⊆ Y) (hc : A.card=C.card) :
    ∃ e : Equiv.Perm α, (∀ x, e x ∈ Y ↔ x ∈ Y) ∧ A.map e.toEmbedding = C := by
  classical
  let A' := A.subtype (fun x => x ∈ Y)
  let C' := C.subtype (fun x => x ∈ Y)
  have hAc : A'.card=A.card := by
    simp only [A',card_subtype,filter_true_of_mem (fun x hx => hA hx)]
  have hCc : C'.card=C.card := by
    simp only [C',card_subtype,filter_true_of_mem (fun x hx => hC hx)]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq A' C' (hAc.trans (hc.trans hCc.symm))
  let E : Equiv.Perm α := e.extendDomain (Equiv.refl {x // x ∈ Y})
  have hE (x : {x // x ∈ Y}) : E x = (e x : α) := by
    exact Equiv.Perm.extendDomain_apply_subtype e (Equiv.refl _) x.property
  refine ⟨E,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Y
    · have hh : E x ∈ Y := by simpa only [hE ⟨x,hx⟩] using (e ⟨x,hx⟩).property
      simp only [hh,hx]
    · have hh : E x = x := Equiv.Perm.extendDomain_apply_not_subtype e (Equiv.refl _) hx
      simp only [hh]
  · calc
      A.map E.toEmbedding = (A'.map (Function.Embedding.subtype _)).map E.toEmbedding := by
        rw [subtype_map_of_mem (fun x hx => hA hx)]
      _ = (A'.map e.toEmbedding).map (Function.Embedding.subtype _) := by
        rw [map_map,map_map]
        congr 1
        ext x
        exact hE x
      _ = C := by rw [he,subtype_map_of_mem (fun x hx => hC hx)]

def groundMap {t : ℕ} (e : Equiv.Perm ℕ) (B : Fin t → Finset ℕ) : Fin t → Finset ℕ :=
  fun i => (B i).map e.toEmbedding

theorem groundMap_inverse {t : ℕ} (e : Equiv.Perm ℕ) (B : Fin t → Finset ℕ) :
    groundMap e.symm (groundMap e B) = B := by
  funext i
  simp [groundMap,map_map]

theorem groundMap_mem {m l t : ℕ} (e : Equiv.Perm ℕ)
    (he : ∀ x, e x ∈ Icc 1 m ↔ x ∈ Icc 1 m)
    {B : Fin t → Finset ℕ} (hB : B ∈ tMatchings m l t) :
    groundMap e B ∈ tMatchings m l t := by
  rw [mem_matching] at hB ⊢
  constructor
  · intro i
    constructor
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact (he a).mpr ((hB.1 i).1 ha)
    · simpa [groundMap] using (hB.1 i).2
  · intro i j hij
    simpa only [groundMap,disjoint_map] using hB.2 i j hij

theorem avg_groundMap (m l t : ℕ) (e : Equiv.Perm ℕ)
    (he : ∀ x, e x ∈ Icc 1 m ↔ x ∈ Icc 1 m)
    (X : (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => X (groundMap e B)) = avg m l t X := by
  have hei (x : ℕ) : e.symm x ∈ Icc 1 m ↔ x ∈ Icc 1 m := by
    simpa using (he (e.symm x)).symm
  unfold avg
  congr 1
  apply sum_bij (fun B _ => groundMap e B)
  · intro B hB
    exact groundMap_mem e he hB
  · intro B hB C hC h
    have hh := congrArg (groundMap e.symm) h
    simpa only [groundMap_inverse] using hh
  · intro B hB
    refine ⟨groundMap e.symm B,groundMap_mem e.symm hei hB,?_⟩
    simpa using groundMap_inverse e.symm B
  · intros
    rfl

end FranklKupavskii2022.EMC.L15Ex

namespace FranklKupavskii2022.EMC.L15Ex
open Finset
set_option maxHeartbeats 1000000

theorem avg_congr (m l t : ℕ) (X Y : (Fin t → Finset ℕ) → ℝ)
    (h : ∀ B ∈ tMatchings m l t, X B=Y B) : avg m l t X = avg m l t Y := by
  unfold avg
  rw [sum_congr rfl h]

theorem avg_finset_sum {α : Type*} (m l t : ℕ) (s : Finset α)
    (X : α → (Fin t → Finset ℕ) → ℝ) :
    avg m l t (fun B => ∑ a ∈ s, X a B) = ∑ a ∈ s, avg m l t (X a) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem avg_fiber_eq (m l t : ℕ) (i : Fin t) (A C : Finset ℕ)
    (hA : A ∈ (Icc 1 m).powersetCard l) (hC : C ∈ (Icc 1 m).powersetCard l) :
    avg m l t (fun B => if B i=A then (1:ℝ) else 0) =
      avg m l t (fun B => if B i=C then (1:ℝ) else 0) := by
  classical
  obtain ⟨e,he,heA⟩ := ground_permutation (Icc 1 m) A C
    (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hC).1
    ((mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hC).2.symm)
  have h := avg_groundMap m l t e he (fun B => if B i=C then (1:ℝ) else 0)
  have hev (B : Fin t → Finset ℕ) : groundMap e B i=C ↔ B i=A := by
    rw [← heA]
    exact (Finset.map_injective e.toEmbedding).eq_iff
  simpa only [hev] using h

theorem avg_indicator_density (m l t : ℕ) (hm : t*l ≤ m)
    (G : Finset (Finset ℕ)) (hG : G ⊆ (Icc 1 m).powersetCard l) (i : Fin t) :
    avg m l t (etaI G i) = density m l G := by
  classical
  let T := (Icc 1 m).powersetCard l
  let A := blocks l t i
  have hA : A ∈ T := by
    exact mem_powersetCard.mpr (((mem_matching _).mp (blocks_mem m l t hm)).1 i)
  let p := avg m l t (fun B => if B i=A then (1:ℝ) else 0)
  have hp (C : Finset ℕ) (hC : C ∈ T) :
      avg m l t (fun B => if B i=C then (1:ℝ) else 0) = p :=
    avg_fiber_eq m l t i C A hC hA
  have hnorm : (T.card:ℝ)*p = 1 := by
    calc
      _ = ∑ C ∈ T, avg m l t (fun B => if B i=C then (1:ℝ) else 0) := by
        symm
        calc
          _ = ∑ _C ∈ T, p := sum_congr rfl (fun C hC => hp C hC)
          _ = _ := by simp
      _ = avg m l t (fun B => ∑ C ∈ T, if B i=C then (1:ℝ) else 0) :=
        (avg_finset_sum m l t T _).symm
      _ = avg m l t (fun _ => (1:ℝ)) := by
        apply avg_congr
        intro B hB
        have hBi : B i ∈ T := mem_powersetCard.mpr (((mem_matching _).mp hB).1 i)
        simp [hBi]
      _ = 1 := avg_const m l t hm 1
  have hcard : T.card=m.choose l := by simp [T,card_powersetCard]
  have hn : (T.card:ℝ) ≠ 0 := by intro h; rw [h,zero_mul] at hnorm; norm_num at hnorm
  calc
    _ = avg m l t (fun B => ∑ C ∈ G, if B i=C then (1:ℝ) else 0) := by
      apply avg_congr
      intro B _
      simp [etaI]
    _ = ∑ C ∈ G, avg m l t (fun B => if B i=C then (1:ℝ) else 0) := avg_finset_sum m l t G _
    _ = (G.card:ℝ)*p := by
      calc
        _ = ∑ _C ∈ G, p := sum_congr rfl (fun C hC => hp C (hG hC))
        _ = _ := by simp
    _ = (G.card:ℝ)/(T.card:ℝ) := by
      apply (eq_div_iff hn).mpr
      nlinarith [hnorm]
    _ = density m l G := by rw [hcard]; rfl

theorem avg_eta_density (m l t : ℕ) (hm : t*l ≤ m)
    (G : Finset (Finset ℕ)) (hG : G ⊆ (Icc 1 m).powersetCard l) (i : Fin t) :
    avg m l t (fun B => (eta G B : ℝ)) = (t:ℝ)*density m l G := by
  rw [avg_eta m l t G i,avg_indicator_density m l t hm G hG i]

theorem covariance_density_lower_bound (m l t : ℕ) (hm : t*l ≤ m)
    (G : Finset (Finset ℕ)) (hG : G ⊆ (Icc 1 m).powersetCard l)
    (i j : Fin t) (hij : i ≠ j) :
    -(density m l G*(1-density m l G))/((t:ℝ)-1) ≤ cov m l t (etaI G i) (etaI G j) := by
  simpa only [avg_indicator_density m l t hm G hG i] using
    covariance_lower_bound m l t hm G i j hij

end FranklKupavskii2022.EMC.L15Ex
-- end lib

namespace FranklKupavskii2022.EMC.L15
open Finset FranklKupavskii2022.EMC FranklKupavskii2022.EMC.L15Ex

theorem eta_le_s {m l t s : ℕ} {Fam : ℕ → Finset (Finset ℕ)}
    (hcross : CrossDependent s Fam) (hnest : Nested s Fam)
    {B : Fin t → Finset ℕ} (hB : B ∈ tMatchings m l t) :
    eta (Fam (s + 1)) B ≤ s := by
  classical
  by_contra hcon
  push Not at hcon
  have hcard : s + 1 ≤ (univ.filter (fun i => B i ∈ Fam (s + 1))).card := by
    unfold eta at hcon; exact hcon
  obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hcard
  let e := T.orderEmbOfFin hTc
  have hdisj := ((mem_matching B).mp hB).2
  apply hcross
  refine ⟨fun i => if h : i - 1 < s + 1 then B (e ⟨i - 1, h⟩) else ∅, ?_, ?_⟩
  · intro i hi
    have hi' := mem_Icc.mp hi
    have h : i - 1 < s + 1 := by omega
    simp only [h, dite_true]
    have hmem : e ⟨i - 1, h⟩ ∈ T := orderEmbOfFin_mem T hTc _
    have := hTS hmem
    simp only [mem_filter] at this
    exact hnest i (s + 1) hi'.1 hi'.2 le_rfl this.2
  · intro i hi j hj hij
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have h1 : i - 1 < s + 1 := by omega
    have h2 : j - 1 < s + 1 := by omega
    simp only [h1, h2, dite_true]
    apply hdisj
    intro heq
    have := e.injective heq
    simp only [Fin.mk.injEq] at this
    omega

/-- pointwise bound, case B1. -/
theorem pw_B1 (X x q s μ T W : ℝ) (hX0 : 0 ≤ X) (hXs : X ≤ s) (hx0 : 0 ≤ x) (hq0 : 0 ≤ q)
    (hs0 : 0 ≤ s) (hT : 0 < T) (hxμ : T ≤ x - μ)
    (h30 : x ≤ X → W ≤ q * X - s * x) (h31 : X ≤ x → W ≤ -(X * (x - q * X / (s + 1)))) :
    W ≤ -x * X + q * X ^ 2 / (s + 1) + (q + x) * s / T ^ 2 * (X - μ) ^ 2 := by
  have hK : 0 ≤ (q + x) * s / T ^ 2 * (X - μ) ^ 2 := by positivity
  rcases le_or_gt X x with h | h
  · have := h31 h
    have e : -(X * (x - q * X / (s + 1))) = -x * X + q * X ^ 2 / (s + 1) := by ring
    linarith
  · have h1 : T ^ 2 ≤ (X - μ) ^ 2 := by
      apply pow_le_pow_left₀ hT.le; linarith
    have h2 : (q + x) * s ≤ (q + x) * s / T ^ 2 * (X - μ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 0 ≤ q * X ^ 2 / (s + 1) := by positivity
    have h4 : x * X ≤ x * s := mul_le_mul_of_nonneg_left hXs hx0
    have h5 : q * X ≤ q * s := mul_le_mul_of_nonneg_left hXs hq0
    have := h30 h.le
    nlinarith

/-- pointwise bound, case B2. -/
theorem pw_B2 (X x q s μ D W : ℝ) (hX0 : 0 ≤ X) (hXs : X ≤ s) (hμ0 : 0 ≤ μ) (hμs : μ ≤ s)
    (hx0 : 0 ≤ x) (hxq : x ≤ q) (hs0 : 0 ≤ s)
    (hg : -x * μ + q * μ ^ 2 / (s + 1) ≤ -D) (hl : q * μ - s * x ≤ -D)
    (h30 : x ≤ X → W ≤ q * X - s * x) (h31 : X ≤ x → W ≤ -(X * (x - q * X / (s + 1)))) :
    W ≤ -D + 2 * q * |X - μ| := by
  have hq0 : 0 ≤ q := le_trans hx0 hxq
  have habs : 0 ≤ |X - μ| := abs_nonneg _
  rcases le_or_gt X x with h | h
  · have hw := h31 h
    set c := q * (X + μ) / (s + 1) - x with hc
    have e : -(X * (x - q * X / (s + 1))) = (-x * μ + q * μ ^ 2 / (s + 1)) + (X - μ) * c := by
      rw [hc]; field_simp; ring
    have hc1 : 0 ≤ q * (X + μ) / (s + 1) := by positivity
    have hc2 : q * (X + μ) / (s + 1) ≤ 2 * q := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hcabs : |c| ≤ 2 * q := by
      rw [abs_le]; constructor <;> [linarith; linarith]
    have hprod : (X - μ) * c ≤ |X - μ| * (2 * q) := by
      calc (X - μ) * c ≤ |(X - μ) * c| := le_abs_self _
        _ = |X - μ| * |c| := abs_mul _ _
        _ ≤ |X - μ| * (2 * q) := mul_le_mul_of_nonneg_left hcabs habs
    linarith
  · have hw := h30 h.le
    have : q * (X - μ) ≤ q * |X - μ| := mul_le_mul_of_nonneg_left (le_abs_self _) hq0
    have : q * |X - μ| ≤ 2 * q * |X - μ| := by nlinarith
    linarith

/-- final arithmetic, case B1. -/
theorem arith_B1 (x q s μ v ε t : ℝ) (hμ0 : 0 ≤ μ) (hv0 : 0 ≤ v) (hv : v ≤ 2 * μ)
    (hqμ : q * μ ≤ s * x - q * ε * t) (hx0 : 0 ≤ x) (hxq : x < q) (hs1 : 1 ≤ s)
    (hεt : 130 ≤ ε * t) :
    -x * μ + q / (s + 1) * (v + μ ^ 2) + 16 * (q + x) / s * v ≤ 0 := by
  have hq0 : 0 < q := lt_of_le_of_lt hx0 hxq
  have hs0 : 0 < s := by linarith
  have e1 : q / (s + 1) * (v + μ ^ 2) ≤ q / (s + 1) * (2 * μ) + μ * (s * x - q * ε * t) / (s + 1) := by
    have : q * μ ^ 2 ≤ μ * (s * x - q * ε * t) := by nlinarith
    have h' : q / (s + 1) * v ≤ q / (s + 1) * (2 * μ) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have h'' : q / (s + 1) * μ ^ 2 = q * μ ^ 2 / (s + 1) := by ring
    have h''' : q * μ ^ 2 / (s + 1) ≤ μ * (s * x - q * ε * t) / (s + 1) :=
      div_le_div_of_nonneg_right this (by positivity)
    nlinarith
  have e2 : 16 * (q + x) / s * v ≤ 16 * (q + x) / s * (2 * μ) :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  -- bracket
  have key : -x + q / (s + 1) * 2 + (s * x - q * ε * t) / (s + 1) + 16 * (q + x) / s * 2 ≤ 0 := by
    have a1 : -x + q / (s + 1) * 2 + (s * x - q * ε * t) / (s + 1) =
        (2 * q - x - q * (ε * t)) / (s + 1) := by field_simp; ring
    have a2 : 16 * (q + x) / s * 2 ≤ 64 * q / s := by
      rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ hs0.le; nlinarith
    have a3 : (2 * q - x - q * (ε * t)) / (s + 1) ≤ -(128 * q) / (s + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have a4 : -(128 * q) / (s + 1) ≤ -(64 * q) / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]; nlinarith
    have a5 : -(64 * q) / s + 64 * q / s = 0 := by ring
    linarith
  have : μ * (-x + q / (s + 1) * 2 + (s * x - q * ε * t) / (s + 1) + 16 * (q + x) / s * 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ0 key
  have e3 : μ * (-x + q / (s + 1) * 2 + (s * x - q * ε * t) / (s + 1) + 16 * (q + x) / s * 2) =
      -x * μ + q / (s + 1) * (2 * μ) + μ * (s * x - q * ε * t) / (s + 1) +
        16 * (q + x) / s * (2 * μ) := by ring
  linarith


theorem two_q_a_le (q a μ D : ℝ) (hq : 0 ≤ q) (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ 2 * μ) (hD0 : 0 ≤ D)
    (hD : 8 * q ^ 2 * μ ≤ D ^ 2) : 2 * q * a ≤ D := by
  have h1 : (2 * q * a) ^ 2 ≤ D ^ 2 := by
    have : (2 * q * a) ^ 2 = 4 * q ^ 2 * a ^ 2 := by ring
    rw [this]
    have : 4 * q ^ 2 * a ^ 2 ≤ 4 * q ^ 2 * (2 * μ) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) hD0 (by norm_num)).mp h1

theorem D_sq_bound (q μ ε t s x : ℝ) (hq : 0 ≤ q) (hμ0 : 0 ≤ μ) (hμs : μ ≤ s) (hst : s + 1 ≤ t)
    (hs0 : 0 ≤ s) (hx0 : 0 ≤ x) (hε : 0 < ε) (hε2t : 200 ≤ ε ^ 2 * t) (hμε : 32 ≤ μ * ε ^ 2) :
    8 * q ^ 2 * μ ≤ (min (q * ε * t) (μ * (x + q * ε * t) / (s + 1))) ^ 2 := by
  have ht0 : 0 < t := by linarith
  rcases min_cases (q * ε * t) (μ * (x + q * ε * t) / (s + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · have e : (q * ε * t) ^ 2 = q ^ 2 * ((ε ^ 2 * t) * t) := by ring
    rw [e]
    have : 8 * μ ≤ (ε ^ 2 * t) * t := by
      have : 200 * t ≤ (ε ^ 2 * t) * t := mul_le_mul_of_nonneg_right hε2t ht0.le
      linarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg q)
    linarith
  · have hB : μ * (q * ε * t) / (s + 1) ≤ μ * (x + q * ε * t) / (s + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hμ0; linarith
    have hB0 : 0 ≤ μ * (q * ε * t) / (s + 1) := by positivity
    have hsq : (μ * (q * ε * t) / (s + 1)) ^ 2 ≤ (μ * (x + q * ε * t) / (s + 1)) ^ 2 :=
      pow_le_pow_left₀ hB0 hB 2
    have e : (μ * (q * ε * t) / (s + 1)) ^ 2 = q ^ 2 * μ * ((μ * ε ^ 2) * (t / (s + 1)) ^ 2) := by
      field_simp
    have h1 : 1 ≤ t / (s + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 ≤ (t / (s + 1)) ^ 2 := one_le_pow₀ h1
    have h3 : 32 ≤ (μ * ε ^ 2) * (t / (s + 1)) ^ 2 := by nlinarith
    have h4 : 8 ≤ (μ * ε ^ 2) * (t / (s + 1)) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ q ^ 2 * μ)
    nlinarith

theorem avg_sq_expand (m l t : ℕ) (hm : t * l ≤ m) (X : (Fin t → Finset ℕ) → ℝ) (x c d : ℝ) :
    avg m l t (fun B => -x * X B + c * (X B * X B) + d * (X B - avg m l t X) ^ 2) =
      -x * avg m l t X + c * (cov m l t X X + avg m l t X ^ 2) + d * cov m l t X X := by
  rw [avg_add, avg_add, avg_smul, avg_smul, avg_smul, centered_square m l t hm]
  unfold cov; ring

theorem core_large_q (m l t : ℕ) (hm : t * l ≤ m) (X W : (Fin t → Finset ℕ) → ℝ)
    (s x q ε : ℝ) (hε : 0 < ε)
    (hX : ∀ B ∈ tMatchings m l t, 0 ≤ X B ∧ X B ≤ s)
    (h30 : ∀ B ∈ tMatchings m l t, x ≤ X B → W B ≤ q * X B - s * x)
    (h31 : ∀ B ∈ tMatchings m l t, X B ≤ x → W B ≤ -(X B * (x - q * X B / (s + 1))))
    (hcov : cov m l t X X ≤ 2 * avg m l t X)
    (hqμ : q * avg m l t X ≤ s * x - q * ε * t)
    (hx : s / 2 ≤ x) (hxq : x < q) (hεt : 200 ≤ ε * t) (hε2t : 200 ≤ ε ^ 2 * t)
    (hs : 128 / ε ^ 2 ≤ s) (hs1 : 1 ≤ s) (hst : s + 1 ≤ t) :
    avg m l t W ≤ 0 := by
  have hμ0 : 0 ≤ avg m l t X := avg_nonneg m l t X (fun B hB => (hX B hB).1)
  have hx0 : 0 ≤ x := by linarith
  have hq0 : 0 < q := lt_of_le_of_lt hx0 hxq
  have hs0 : 0 ≤ s := by linarith
  have hμs : avg m l t X ≤ s := by
    have h1 : q * avg m l t X ≤ q * s := by
      have : 0 ≤ q * ε * t := by have : (0:ℝ) < t := by linarith
                                 positivity
      have : s * x ≤ s * q := mul_le_mul_of_nonneg_left hxq.le hs0
      linarith
    exact le_of_mul_le_mul_left h1 hq0
  have hv0 : 0 ≤ cov m l t X X := cov_self_nonneg m l t hm X
  rcases lt_or_ge (avg m l t X) (32 / ε ^ 2) with hsmall | hbig
  · -- case B1
    have hT : s / 4 ≤ x - avg m l t X := by
      have : 32 / ε ^ 2 = (128 / ε ^ 2) / 4 := by ring
      linarith
    have hpw : ∀ B ∈ tMatchings m l t, W B ≤ -x * X B + q / (s + 1) * (X B * X B) +
        16 * (q + x) / s * (X B - avg m l t X) ^ 2 := by
      intro B hB
      have := pw_B1 (X B) x q s (avg m l t X) (s / 4) (W B) (hX B hB).1 (hX B hB).2 hx0 hq0.le
        hs0 (by positivity) hT (h30 B hB) (h31 B hB)
      have e1 : (q + x) * s / (s / 4) ^ 2 = 16 * (q + x) / s := by field_simp; ring
      have e2 : q * X B ^ 2 / (s + 1) = q / (s + 1) * (X B * X B) := by ring
      rw [e1, e2] at this; exact this
    have h1 := avg_mono m l t _ _ hpw
    rw [avg_sq_expand m l t hm] at h1
    have := arith_B1 x q s (avg m l t X) (cov m l t X X) ε t hμ0 hv0 hcov hqμ hx0 hxq hs1
      (by linarith)
    linarith
  · -- case B2
    set μ := avg m l t X with hμ
    set D := min (q * ε * t) (μ * (x + q * ε * t) / (s + 1)) with hD
    have hD0 : 0 ≤ D := by
      have : (0:ℝ) < t := by linarith
      apply le_min <;> positivity
    have hl : q * μ - s * x ≤ -D := by
      have : D ≤ q * ε * t := min_le_left _ _
      linarith
    have hg : -x * μ + q * μ ^ 2 / (s + 1) ≤ -D := by
      have h1 : q * μ ^ 2 ≤ μ * (s * x - q * ε * t) := by
        have := mul_le_mul_of_nonneg_left hqμ hμ0; nlinarith
      have h2 : q * μ ^ 2 / (s + 1) ≤ μ * (s * x - q * ε * t) / (s + 1) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : -x * μ + μ * (s * x - q * ε * t) / (s + 1) = -(μ * (x + q * ε * t) / (s + 1)) := by
        field_simp; ring
      have : D ≤ μ * (x + q * ε * t) / (s + 1) := min_le_right _ _
      linarith
    have hpw : ∀ B ∈ tMatchings m l t, W B ≤ -D + 2 * q * |X B - μ| := fun B hB =>
      pw_B2 (X B) x q s μ D (W B) (hX B hB).1 (hX B hB).2 hμ0 hμs hx0 hxq.le hs0 hg hl
        (h30 B hB) (h31 B hB)
    have h1 := avg_mono m l t _ _ hpw
    rw [avg_add, avg_const m l t hm, avg_smul] at h1
    have ha0 : 0 ≤ avg m l t (fun B => |X B - μ|) := avg_nonneg m l t _ (fun B _ => abs_nonneg _)
    have ha : (avg m l t (fun B => |X B - μ|)) ^ 2 ≤ 2 * μ := by
      have h := cov_self_nonneg m l t hm (fun B => |X B - μ|)
      unfold cov at h
      have e : avg m l t (fun B => |X B - μ| * |X B - μ|) = cov m l t X X := by
        rw [← centered_square m l t hm]
        apply avg_congr; intro B _; rw [abs_mul_abs_self, hμ, sq]
      rw [e] at h
      nlinarith
    have hDsq := D_sq_bound q μ ε t s x hq0.le hμ0 hμs hst hs0 hx0 hε hε2t (by
      have h' : 32 / ε ^ 2 * ε ^ 2 = 32 := by field_simp
      have := mul_le_mul_of_nonneg_right hbig (sq_nonneg ε)
      linarith)
    have := two_q_a_le q _ μ D hq0.le ha0 ha hD0 hDsq
    linarith

end FranklKupavskii2022.EMC.L15

namespace FranklKupavskii2022.EMC.L15
open Finset FranklKupavskii2022.EMC FranklKupavskii2022.EMC.L15Ex

theorem lemma18_at {s t l m : ℕ} {x q : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ s + 1) (hq1 : 1 ≤ q)
    (hq2 : q ≤ s + 1) (ht : (s : ℝ) + x + 1 ≤ t) {Fam : ℕ → Finset (Finset ℕ)}
    (hFam : ∀ i ∈ Finset.Icc 1 (s + 1), Fam i ⊆ (Finset.Icc 1 m).powersetCard l)
    (hcross : CrossDependent s Fam) (hnest : Nested s Fam) (htl : t * l ≤ m)
    {B : Fin t → Finset ℕ} (hB : B ∈ tMatchings m l t) :
    (x ≤ (eta (Fam (s + 1)) B : ℝ) → ∑ i ∈ Finset.Icc 1 s, (eta (Fam i) B : ℝ) +
        q * eta (Fam (s + 1)) B ≤ s * t + q * eta (Fam (s + 1)) B - s * x) ∧
    ((eta (Fam (s + 1)) B : ℝ) ≤ x → ∑ i ∈ Finset.Icc 1 s, (eta (Fam i) B : ℝ) +
        q * eta (Fam (s + 1)) B ≤ s * t - eta (Fam (s + 1)) B *
          (x - q * eta (Fam (s + 1)) B / (s + 1))) := by
  unfold tMatchings at hB
  rw [mem_filter, Fintype.mem_piFinset] at hB
  exact fixed_matching_bound s t l x q hx1 hx2 hq1 hq2 ht (Icc 1 m) Fam hFam hcross hnest
    (by simpa using htl) B hB.1 hB.2

end FranklKupavskii2022.EMC.L15

open FranklKupavskii2022.EMC FranklKupavskii2022.EMC.L15Ex FranklKupavskii2022.EMC.L15 in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (m l t : ℕ) (Fam : ℕ → Finset (Finset ℕ)) (x q α : ℝ),
      (∀ i ∈ Finset.Icc 1 (s + 1), Fam i ⊆ (Finset.Icc 1 m).powersetCard l) →
      CrossDependent s Fam → Nested s Fam → t * l ≤ m →
      (s : ℝ) / 2 ≤ x → x ≤ s + 1 → 0 < q → q ≤ s + 1 → 0 ≤ α → α ≤ 1 →
      ((Fam (s + 1)).card : ℝ) = α * (m.choose l : ℝ) →
      (α + ε) * t ≤ s * x / q → (s : ℝ) + x + 1 ≤ t →
      ∑ i ∈ Finset.Icc 1 s, ((Fam i).card : ℝ) + q * (Fam (s + 1)).card ≤
        s * (m.choose l : ℝ) := by
  refine ⟨⌈200 / ε ^ 2 + 200 / ε⌉₊ + 2, ?_⟩
  intro s hs m l t Fam x q α hFam hcross hnest htl hx1 hx2 hq0 hq2 hα0 hα1 hcard hαε ht
  have hsR : 200 / ε ^ 2 + 200 / ε + 2 ≤ (s : ℝ) := by
    have h1 : ((⌈200 / ε ^ 2 + 200 / ε⌉₊ + 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
    have h2 := Nat.le_ceil (200 / ε ^ 2 + 200 / ε)
    push_cast at h1; linarith
  have hε1 : 0 ≤ 200 / ε := by positivity
  have hε2 : 0 ≤ 200 / ε ^ 2 := by positivity
  have hs2 : (2 : ℝ) ≤ s := by linarith
  have hx1' : (1 : ℝ) ≤ x := by linarith
  have htR : (4 : ℝ) ≤ t := by linarith
  have ht2 : 2 ≤ t := by exact_mod_cast (by linarith : (2 : ℝ) ≤ t)
  have hl : l ≤ m := le_trans (Nat.le_mul_of_pos_left l (by omega)) htl
  have hC : (0 : ℝ) < (m.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hFs : Fam (s + 1) ⊆ (Finset.Icc 1 m).powersetCard l := hFam (s + 1) (by simp)
  have hdens : density m l (Fam (s + 1)) = α := by
    unfold density; rw [hcard]; field_simp
  set X : (Fin t → Finset ℕ) → ℝ := fun B => (eta (Fam (s + 1)) B : ℝ) with hXdef
  have hμ : avg m l t X = t * α := by
    rw [hXdef, avg_eta_density m l t htl _ hFs ⟨0, by omega⟩, hdens]
  set V : (Fin t → Finset ℕ) → ℝ :=
    fun B => ∑ i ∈ Finset.Icc 1 s, (eta (Fam i) B : ℝ) + q * X B with hVdef
  have havgV : avg m l t V = ∑ i ∈ Finset.Icc 1 s, (t : ℝ) * (((Fam i).card : ℝ) / m.choose l)
      + q * ((t : ℝ) * (((Fam (s + 1)).card : ℝ) / m.choose l)) := by
    rw [hVdef, avg_add, avg_finset_sum, avg_smul, hμ, ← hdens]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∈ Finset.Icc 1 (s + 1) := by
      simp only [Finset.mem_Icc] at hi ⊢; omega
    rw [avg_eta_density m l t htl _ (hFam i hi') ⟨0, by omega⟩]
    rfl
  have hX : ∀ B ∈ tMatchings m l t, 0 ≤ X B ∧ X B ≤ s := by
    intro B hB
    refine ⟨by positivity, ?_⟩
    show (eta (Fam (s + 1)) B : ℝ) ≤ s
    exact_mod_cast eta_le_s hcross hnest hB
  have hεt : 200 ≤ ε * t := by
    have h1 : 200 / ε ≤ t := by linarith
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hε2t : 200 ≤ ε ^ 2 * t := by
    have h1 : 200 / ε ^ 2 ≤ t := by linarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  -- key bound
  have key : avg m l t V ≤ s * t := by
    rcases le_or_gt q x with hqx | hqx
    · set q₁ := max q 1 with hq₁
      have hq₁1 : 1 ≤ q₁ := le_max_right _ _
      have hq₁x : q₁ ≤ x := max_le hqx hx1'
      have hpw : ∀ B ∈ tMatchings m l t, V B ≤ (fun _ => (s : ℝ) * t) B := by
        intro B hB
        have R := lemma18_at hx1' hx2 hq₁1 (by linarith) ht hFam hcross hnest htl hB
        have hXB := hX B hB
        have hle : q * X B ≤ q₁ * X B := mul_le_mul_of_nonneg_right (le_max_left _ _) hXB.1
        show ∑ i ∈ Finset.Icc 1 s, (eta (Fam i) B : ℝ) + q * X B ≤ s * t
        rcases le_or_gt x (X B) with h | h
        · have := R.1 h
          have a1 : q₁ * X B ≤ x * X B := mul_le_mul_of_nonneg_right hq₁x hXB.1
          have a2 : x * X B ≤ x * s := mul_le_mul_of_nonneg_left hXB.2 (by linarith)
          simp only [hXdef] at hle a1 a2 hXB ⊢
          linarith
        · have := R.2 h.le
          have a1 : q₁ * X B / (s + 1) ≤ x := by
            rw [div_le_iff₀ (by positivity)]
            have : q₁ * X B ≤ x * s := le_trans
              (mul_le_mul_of_nonneg_right hq₁x hXB.1) (mul_le_mul_of_nonneg_left hXB.2 (by linarith))
            nlinarith
          have a2 : 0 ≤ X B * (x - q₁ * X B / (s + 1)) := mul_nonneg hXB.1 (by linarith)
          simp only [hXdef] at hle a1 a2 hXB ⊢
          linarith
      have := avg_mono m l t _ _ hpw
      rwa [avg_const m l t htl] at this
    · have hq1 : 1 ≤ q := by linarith
      set W : (Fin t → Finset ℕ) → ℝ := fun B => V B - s * t with hWdef
      have hW : avg m l t W = avg m l t V - s * t := by
        rw [hWdef, avg_sub, avg_const m l t htl]
      have h30 : ∀ B ∈ tMatchings m l t, x ≤ X B → W B ≤ q * X B - s * x := by
        intro B hB h
        have := (lemma18_at hx1' hx2 hq1 hq2 ht hFam hcross hnest htl hB).1 h
        simp only [hWdef, hVdef, hXdef] at this ⊢
        linarith
      have h31 : ∀ B ∈ tMatchings m l t, X B ≤ x →
          W B ≤ -(X B * (x - q * X B / (s + 1))) := by
        intro B hB h
        have := (lemma18_at hx1' hx2 hq1 hq2 ht hFam hcross hnest htl hB).2 h
        simp only [hWdef, hVdef, hXdef] at this ⊢
        linarith
      have hcov : cov m l t X X ≤ 2 * avg m l t X := by
        have i0 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp
        have hc := variance_bound_of_covariance m l t (Fam (s + 1)) _ _ i0 (by
          rw [avg_indicator_density m l t htl _ hFs]
          exact le_trans (le_abs_self _)
            (indicator_covariance_bound m l t htl _ hFs _ _ i0))
        rw [avg_indicator_density m l t htl _ hFs, hdens] at hc
        rw [hμ]
        have : α * (1 - α) ≤ α := by nlinarith
        have h2 : 2 * (t : ℝ) * (α * (1 - α)) ≤ 2 * t * α :=
          mul_le_mul_of_nonneg_left this (by positivity)
        simp only [hXdef] at hc ⊢
        linarith
      have hqμ : q * avg m l t X ≤ s * x - q * ε * t := by
        rw [hμ]
        have := (le_div_iff₀ hq0).mp hαε
        nlinarith
      have hs128 : 128 / ε ^ 2 ≤ s := by
        have : 128 / ε ^ 2 ≤ 200 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      have := core_large_q m l t htl X W s x q ε hε hX h30 h31 hcov hqμ hx1 hqx hεt hε2t hs128
        (by linarith) (by linarith)
      linarith
  rw [havgV] at key
  have e : ∑ i ∈ Finset.Icc 1 s, (t : ℝ) * (((Fam i).card : ℝ) / m.choose l)
      + q * ((t : ℝ) * (((Fam (s + 1)).card : ℝ) / m.choose l)) =
      (t / m.choose l) * (∑ i ∈ Finset.Icc 1 s, ((Fam i).card : ℝ) + q * (Fam (s + 1)).card) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · ring
  rw [e] at key
  have htC : 0 < (t : ℝ) / m.choose l := by positivity
  have e2 : (t : ℝ) / m.choose l * (s * m.choose l) = s * t := by field_simp
  rw [← e2] at key
  exact le_of_mul_le_mul_left key htC

