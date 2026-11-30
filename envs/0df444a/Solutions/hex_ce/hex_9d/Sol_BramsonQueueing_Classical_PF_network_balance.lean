-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.network_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:16:53.460056+00:00
-- url     : https://prove2.me/submissions/0efa5049-cba1-4803-ab2e-1ac48d9de4a3

import Definitions.hex_ba.hex_3f.Def_BramsonQueueing_Classical_Network

open scoped NNReal ENNReal

namespace BramsonQueueing.Classical
namespace PFnb

theorem etsum_fsum {ι β : Type*} (s : Finset ι) (f : ι → β → ℝ≥0∞) :
    ∑' b, ∑ i ∈ s, f i b = ∑ i ∈ s, ∑' b, f i b :=
  Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)

variable {J : Type*} [Fintype J] [DecidableEq J] {S : J → Type*}

theorem lift_in (π : ∀ j, S j → ℝ≥0∞) (j : J) (r : S j → S j → ℝ≥0∞) (y : ∀ j, S j) :
    ∑' x : (∀ j, S j), (∏ h, π h (x h)) * liftRate j r x y =
      (∏ h ∈ Finset.univ.erase j, π h (y h)) * ∑' a, π j a * r a (y j) := by
  have hinj : Function.Injective (fun a : S j => Function.update y j a) :=
    Function.update_injective y j
  rw [← hinj.tsum_eq]
  · rw [← ENNReal.tsum_mul_left]
    congr 1; funext a
    simp only [liftRate]
    rw [if_pos (fun h hh => Function.update_of_ne hh a y)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    rw [Finset.prod_congr rfl (fun h hh => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)])]
    ring
  · intro x hx
    simp only [Function.mem_support] at hx
    refine ⟨x j, ?_⟩
    by_cases hc : ∀ h, h ≠ j → x h = y h
    · funext h
      by_cases hh : h = j
      · subst hh; simp
      · simp only; rw [Function.update_of_ne hh]; exact (hc h hh).symm
    · exfalso; apply hx; simp [liftRate, hc]

theorem lift_out (j : J) (r : S j → S j → ℝ≥0∞) (y : ∀ j, S j) :
    ∑' z : (∀ j, S j), liftRate j r y z = ∑' a, r (y j) a := by
  have hinj : Function.Injective (fun a : S j => Function.update y j a) :=
    Function.update_injective y j
  rw [← hinj.tsum_eq]
  · congr 1; funext a
    simp only [liftRate]
    rw [if_pos (fun h hh => (Function.update_of_ne hh a y).symm)]
    simp
  · intro x hx
    simp only [Function.mem_support] at hx
    refine ⟨x j, ?_⟩
    by_cases hc : ∀ h, h ≠ j → y h = x h
    · funext h
      by_cases hh : h = j
      · subst hh; simp
      · simp only; rw [Function.update_of_ne hh]; exact (hc h hh)
    · exfalso; apply hx; simp [liftRate, hc]

theorem prod_split (π : ∀ j, S j → ℝ≥0∞) (y : ∀ j, S j) (j : J) :
    ∏ h, π h (y h) = π j (y j) * ∏ h ∈ Finset.univ.erase j, π h (y h) :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm

section traffic
variable {C : Type*} [Fintype C]

open _root_.Classical in
theorem paths_tsum (R : Routing C) (k l : C) :
    ∑' n, R.paths n k l = (if k = l then 1 else 0) +
      ∑ h, (∑' n, R.paths n k h) * (R.probability h l : ℝ≥0∞) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  simp only [Routing.paths]
  rw [etsum_fsum]
  exact Finset.sum_congr rfl fun h _ => ENNReal.tsum_mul_right

theorem traffic_eq (R : Routing C) (l : C) :
    R.traffic l = (R.external l : ℝ≥0∞) +
      ∑ k, R.traffic k * (R.probability k l : ℝ≥0∞) := by
  classical
  simp only [Routing.traffic]
  simp_rw [paths_tsum R _ l, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem traffic_ne_top (R : Routing C) (hR : R.Valid) (k : C) : R.traffic k ≠ ⊤ := by
  simp only [Routing.traffic]
  exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (hR.2 i k)

theorem escape_add (R : Routing C) (hR : R.Valid) (k : C) :
    R.escape k + ∑ l, (R.probability k l : ℝ≥0∞) = 1 := by
  simp only [Routing.escape]
  rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_add, tsub_add_cancel_of_le (hR.1 k)]
  simp

theorem escape_traffic (R : Routing C) (hR : R.Valid) :
    ∑ k, R.escape k * R.traffic k = ∑ k, (R.external k : ℝ≥0∞) := by
  have hX : ∑ k, R.traffic k * ∑ l, (R.probability k l : ℝ≥0∞) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (traffic_ne_top R hR k) ?_
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top
  have h1 : ∑ k, R.traffic k = ∑ k, R.escape k * R.traffic k +
      ∑ k, R.traffic k * ∑ l, (R.probability k l : ℝ≥0∞) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, ← mul_add, escape_add R hR k, mul_one]
  have h2 : ∑ k, R.traffic k = ∑ k, (R.external k : ℝ≥0∞) +
      ∑ k, R.traffic k * ∑ l, (R.probability k l : ℝ≥0∞) := by
    conv_lhs => rw [Finset.sum_congr rfl fun l _ => traffic_eq R l]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1] at h2
  exact (ENNReal.add_left_inj hX).1 h2

end traffic

section net
variable {C : Type*} [Fintype C]

theorem rem_zero {T : Type*} (M : Node T C) (hM : M.Valid) (k : C) (hk : k ∉ M.classes)
    (a b : T) : M.remove k a b = 0 := by
  by_contra h
  exact hk (hM.2.2.1 k a b (pos_iff_ne_zero.2 h)).1

theorem ins_zero {T : Type*} (M : Node T C) (hM : M.Valid) (k : C) (hk : k ∉ M.classes)
    (a b : T) : M.insert k a b = 0 := by
  have h := hM.1 k a
  rw [if_neg hk] at h
  exact ENNReal.tsum_eq_zero.1 h b

theorem ins_one {T : Type*} (M : Node T C) (hM : M.Valid) (k : C) (hk : k ∈ M.classes)
    (a : T) : ∑' b, M.insert k a b = 1 := by
  have h := hM.1 k a
  rwa [if_pos hk] at h

theorem inflow_rem (station : C → J) (N : ∀ j, Node (S j) C) (R : Routing C)
    (hcls : ∀ j k, k ∈ (N j).classes ↔ station k = j)
    (π : ∀ j, S j → ℝ≥0∞)
    (h1 : ∀ j k, k ∈ (N j).classes → ∀ x,
      ∑' x', π j x' * (N j).remove k x' x = R.traffic k * π j x) (k : C) (z : ∀ j, S j) :
    ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
      liftRate (station k) ((N (station k)).remove k) x z = R.traffic k * ∏ h, π h (z h) := by
  rw [lift_in, h1 _ k ((hcls _ _).2 rfl), prod_split π z (station k)]
  ring

theorem group_ins (station : C → J) (N : ∀ j, Node (S j) C)
    (hN : ∀ j, (N j).Valid) (hcls : ∀ j k, k ∈ (N j).classes ↔ station k = j)
    (π : ∀ j, S j → ℝ≥0∞) (lam : C → ℝ≥0∞) (y : ∀ j, S j) :
    ∑ l, lam l * ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
        ∑' a, π (station l) a * (N (station l)).insert l a (y (station l))) =
      ∑ j, (∏ h ∈ Finset.univ.erase j, π h (y h)) *
        ∑' a, π j a * ∑ k, lam k * (N j).insert k a (y j) := by
  have : ∀ j, (∏ h ∈ Finset.univ.erase j, π h (y h)) *
        ∑' a, π j a * ∑ k, lam k * (N j).insert k a (y j) =
      ∑ k, lam k * ((∏ h ∈ Finset.univ.erase j, π h (y h)) *
        ∑' a, π j a * (N j).insert k a (y j)) := by
    intro j
    simp_rw [Finset.mul_sum]
    rw [etsum_fsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    congr 1; funext a; ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (station l)]
  · intro j _ hj
    have hl : l ∉ (N j).classes := fun h => hj ((hcls j l).1 h).symm
    simp [ins_zero (N j) (hN j) l hl]
  · simp

theorem in_flow (station : C → J) (N : ∀ j, Node (S j) C) (R : Routing C)
    (hN : ∀ j, (N j).Valid)
    (hcls : ∀ j k, k ∈ (N j).classes ↔ station k = j)
    (π : ∀ j, S j → ℝ≥0∞)
    (h1 : ∀ j k, k ∈ (N j).classes → ∀ x,
      ∑' x', π j x' * (N j).remove k x' x = R.traffic k * π j x)
    (h2 : ∀ j x, ∑' x', π j x' * ((N j).internal x' x + ∑ k, R.traffic k * (N j).insert k x' x) =
      π j x * ((∑ k, ∑' y, (N j).remove k x y) + ∑' y, (N j).internal x y)) (y : ∀ j, S j) :
    ∑' x : (∀ j, S j), (∏ h, π h (x h)) * ((∑ j, liftRate j (N j).internal x y) +
      (∑ k, ∑ l, ∑' z : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) x z *
        (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) z y) +
      ∑ k, ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) x y +
        liftRate (station k) ((N (station k)).remove k) x y * R.escape k)) =
    (∏ h, π h (y h)) * (∑ j, ((∑ k, ∑' c, (N j).remove k (y j) c) + ∑' c, (N j).internal (y j) c)
      + ∑ k, R.escape k * R.traffic k) := by
  have hT1 : ∑' x : (∀ j, S j), (∏ h, π h (x h)) * (∑ j, liftRate j (N j).internal x y) =
      ∑ j, (∏ h ∈ Finset.univ.erase j, π h (y h)) * ∑' a, π j a * (N j).internal a (y j) := by
    simp_rw [Finset.mul_sum]
    rw [etsum_fsum]
    exact Finset.sum_congr rfl fun j _ => lift_in π j _ y
  have hIns : ∀ l, ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
      liftRate (station l) ((N (station l)).insert l) x y =
      (∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
        ∑' a, π (station l) a * (N (station l)).insert l a (y (station l)) :=
    fun l => lift_in π (station l) _ y
  have hT2 : ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
      (∑ k, ∑ l, ∑' z : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) x z *
        (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) z y) =
      ∑ l, (∑ k, R.traffic k * (R.probability k l : ℝ≥0∞)) *
        ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
          ∑' a, π (station l) a * (N (station l)).insert l a (y (station l))) := by
    simp_rw [Finset.mul_sum]
    rw [etsum_fsum]
    simp_rw [etsum_fsum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := inflow_rem station N R hcls π h1 k
    calc ∑' x : (∀ j, S j), (∏ h, π h (x h)) * ∑' z : (∀ j, S j),
          liftRate (station k) ((N (station k)).remove k) x z * (R.probability k l : ℝ≥0∞) *
            liftRate (station l) ((N (station l)).insert l) z y
        = ∑' x : (∀ j, S j), ∑' z : (∀ j, S j), (∏ h, π h (x h)) *
          (liftRate (station k) ((N (station k)).remove k) x z * (R.probability k l : ℝ≥0∞) *
            liftRate (station l) ((N (station l)).insert l) z y) := by
          congr 1; funext x; rw [ENNReal.tsum_mul_left]
      _ = ∑' z : (∀ j, S j), ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
          (liftRate (station k) ((N (station k)).remove k) x z * (R.probability k l : ℝ≥0∞) *
            liftRate (station l) ((N (station l)).insert l) z y) := ENNReal.tsum_comm
      _ = ∑' z : (∀ j, S j), (R.traffic k * ∏ h, π h (z h)) *
          ((R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) z y) := by
          refine tsum_congr fun z => ?_
          rw [← this z, ← ENNReal.tsum_mul_right]; congr 1; funext x; ring
      _ = R.traffic k * (R.probability k l : ℝ≥0∞) * ∑' z : (∀ j, S j), (∏ h, π h (z h)) *
          liftRate (station l) ((N (station l)).insert l) z y := by
          rw [← ENNReal.tsum_mul_left]; congr 1; funext z; ring
      _ = _ := by rw [hIns l]
  have hT3 : ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
      ∑ k, ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) x y +
        liftRate (station k) ((N (station k)).remove k) x y * R.escape k) =
      ∑ l, (R.external l : ℝ≥0∞) * ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
          ∑' a, π (station l) a * (N (station l)).insert l a (y (station l))) +
      ∑ k, R.escape k * R.traffic k * ∏ h, π h (y h) := by
    simp_rw [Finset.mul_sum, mul_add]
    rw [etsum_fsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.tsum_add]
    have e1 : ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
        ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) x y) =
        (R.external k : ℝ≥0∞) * ((∏ h ∈ Finset.univ.erase (station k), π h (y h)) *
          ∑' a, π (station k) a * (N (station k)).insert k a (y (station k))) := by
      rw [← hIns k, ← ENNReal.tsum_mul_left]; congr 1; funext x; ring
    have e2 : ∑' x : (∀ j, S j), (∏ h, π h (x h)) *
        (liftRate (station k) ((N (station k)).remove k) x y * R.escape k) =
        R.escape k * R.traffic k * ∏ h, π h (y h) := by
      rw [mul_assoc, ← inflow_rem station N R hcls π h1 k y, ← ENNReal.tsum_mul_left]
      congr 1; funext x; ring
    rw [e1, e2]
  have hA : (∑ l, (∑ k, R.traffic k * (R.probability k l : ℝ≥0∞)) *
        ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
          ∑' a, π (station l) a * (N (station l)).insert l a (y (station l)))) +
      ∑ l, (R.external l : ℝ≥0∞) * ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
          ∑' a, π (station l) a * (N (station l)).insert l a (y (station l))) =
      ∑ l, R.traffic l * ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
          ∑' a, π (station l) a * (N (station l)).insert l a (y (station l))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_mul, traffic_eq R l, add_comm]
  have hB : (∑ j, (∏ h ∈ Finset.univ.erase j, π h (y h)) * ∑' a, π j a * (N j).internal a (y j)) +
      ∑ l, R.traffic l * ((∏ h ∈ Finset.univ.erase (station l), π h (y h)) *
          ∑' a, π (station l) a * (N (station l)).insert l a (y (station l))) =
      (∏ h, π h (y h)) * ∑ j, ((∑ k, ∑' c, (N j).remove k (y j) c) + ∑' c, (N j).internal (y j) c) := by
    rw [group_ins station N hN hcls π R.traffic y, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← ENNReal.tsum_add]
    simp_rw [← mul_add]
    rw [h2 j (y j), prod_split π y j]
    ring
  conv_lhs => arg 1; ext x; rw [mul_add, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, hT1, hT2, hT3]
  rw [show ∀ a b c d : ℝ≥0∞, a + b + (c + d) = (a + (b + c)) + d from fun a b c d => by ring,
    hA, hB, mul_add]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem out_flow (station : C → J) (N : ∀ j, Node (S j) C) (R : Routing C)
    (hR : R.Valid) (hN : ∀ j, (N j).Valid)
    (hcls : ∀ j k, k ∈ (N j).classes ↔ station k = j) (y : ∀ j, S j) :
    ∑' z : (∀ j, S j), ((∑ j, liftRate j (N j).internal y z) +
      (∑ k, ∑ l, ∑' w : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) y w *
        (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) w z) +
      ∑ k, ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) y z +
        liftRate (station k) ((N (station k)).remove k) y z * R.escape k)) =
    ∑ j, ((∑ k, ∑' c, (N j).remove k (y j) c) + ∑' c, (N j).internal (y j) c) +
      ∑ k, (R.external k : ℝ≥0∞) := by
  have hB1 : ∀ l (w : ∀ j, S j),
      ∑' z : (∀ j, S j), liftRate (station l) ((N (station l)).insert l) w z = 1 := by
    intro l w
    rw [lift_out]
    exact ins_one (N (station l)) (hN _) l ((hcls _ _).2 rfl) _
  have hR' : ∀ k, ∑' w : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) y w =
      ∑' c, (N (station k)).remove k (y (station k)) c := fun k => lift_out _ _ y
  have hU1 : ∑' z : (∀ j, S j), (∑ j, liftRate j (N j).internal y z) =
      ∑ j, ∑' c, (N j).internal (y j) c := by
    rw [etsum_fsum]
    exact Finset.sum_congr rfl fun j _ => lift_out j _ y
  have hU2 : ∑' z : (∀ j, S j), (∑ k, ∑ l, ∑' w : (∀ j, S j),
      liftRate (station k) ((N (station k)).remove k) y w *
        (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) w z) =
      ∑ k, (∑ l, (R.probability k l : ℝ≥0∞)) * ∑' c, (N (station k)).remove k (y (station k)) c := by
    rw [etsum_fsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [etsum_fsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.tsum_comm, ← hR' k, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [ENNReal.tsum_mul_left, hB1 l w]
    ring
  have hU3 : ∑' z : (∀ j, S j), ∑ k, ((R.external k : ℝ≥0∞) *
      liftRate (station k) ((N (station k)).insert k) y z +
        liftRate (station k) ((N (station k)).remove k) y z * R.escape k) =
      ∑ k, ((R.external k : ℝ≥0∞) + R.escape k *
        ∑' c, (N (station k)).remove k (y (station k)) c) := by
    rw [etsum_fsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hB1, hR' k]
    ring
  have hRem : ∑ j, ∑ k, ∑' c, (N j).remove k (y j) c =
      ∑ k, ∑' c, (N (station k)).remove k (y (station k)) c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (station k)]
    · intro j _ hj
      have hk : k ∉ (N j).classes := fun h => hj ((hcls j k).1 h).symm
      simp [rem_zero (N j) (hN j) k hk]
    · simp
  rw [ENNReal.tsum_add, ENNReal.tsum_add, hU1, hU2, hU3, Finset.sum_add_distrib,
    Finset.sum_add_distrib (s := Finset.univ) (f := fun j => ∑ k, ∑' c, (N j).remove k (y j) c),
    hRem]
  have : ∑ k, (∑ l, (R.probability k l : ℝ≥0∞)) * ∑' c, (N (station k)).remove k (y (station k)) c +
      ∑ k, R.escape k * ∑' c, (N (station k)).remove k (y (station k)) c =
      ∑ k, ∑' c, (N (station k)).remove k (y (station k)) c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_mul, add_comm, escape_add R hR k, one_mul]
  rw [← this]
  ring

end net

theorem diag {X : Type*} (raw : X → X → ℝ≥0∞) (p : X → ℝ≥0∞) (y : X) (hpy : p y ≠ ⊤)
    (hfin : ∑' z, raw y z ≠ ⊤) (h : ∑' x, p x * raw x y = p y * ∑' z, raw y z) :
    ∑' x, p x * offRate raw x y = p y * ∑' z, offRate raw y z := by
  classical
  have e1 := ENNReal.tsum_eq_add_tsum_ite (f := fun x => p x * raw x y) y
  have e2 := ENNReal.tsum_eq_add_tsum_ite (f := fun z => raw y z) y
  have o1 : ∑' x, p x * offRate raw x y = ∑' x, ite (x = y) 0 (p x * raw x y) :=
    tsum_congr fun x => by by_cases hx : x = y <;> simp [offRate, hx]
  have o2 : ∑' z, offRate raw y z = ∑' z, ite (z = y) 0 (raw y z) :=
    tsum_congr fun z => by
      by_cases hz : z = y
      · simp [offRate, hz]
      · simp [offRate, hz, Ne.symm hz]
  rw [o1, o2]
  rw [e1, e2, mul_add] at h
  have hd : p y * raw y y ≠ ⊤ :=
    ENNReal.mul_ne_top hpy (ne_top_of_le_ne_top hfin (ENNReal.le_tsum y))
  convert (ENNReal.add_right_inj hd).1 h using 2

end PFnb
end BramsonQueueing.Classical

open BramsonQueueing.Classical

theorem solution {J C : Type*} [Fintype J] [Fintype C] {S : J → Type*}
    [∀ j, Countable (S j)]
    (station : C → J) (N : ∀ j, Node (S j) C) (R : Routing C)
    (hR : R.Valid) (hN : ∀ j, (N j).Valid)
    (hcls : ∀ j k, k ∈ (N j).classes ↔ station k = j)
    (π : ∀ j, S j → ℝ≥0∞) (hfin : ∀ j x, π j x ≠ ⊤)
    (h1 : ∀ j k, k ∈ (N j).classes → ∀ x,
      ∑' x', π j x' * (N j).remove k x' x = R.traffic k * π j x)
    (h2 : ∀ j x, ∑' x', π j x' * ((N j).internal x' x + ∑ k, R.traffic k * (N j).insert k x' x) =
      π j x * ((∑ k, ∑' y, (N j).remove k x y) + ∑' y, (N j).internal x y)) (y : ∀ j, S j) :
    ∑' x, (∏ j, π j (x j)) * offRate (network station N R).rate x y =
      (∏ j, π j (y j)) * exitRate (network station N R).rate y := by
  classical
  let raw : (∀ j, S j) → (∀ j, S j) → ℝ≥0∞ := fun u v =>
    (∑ j, liftRate j (N j).internal u v) +
      (∑ k, ∑ l, ∑' w : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) u w *
        (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) w v) +
      ∑ k, ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) u v +
        liftRate (station k) ((N (station k)).remove k) u v * R.escape k)
  have hoff : ∀ x z, offRate (network station N R).rate x z = offRate raw x z := by
    intro x z
    simp only [offRate, MarkedQueue.rate]
    split_ifs <;> rfl
  have hout := PFnb.out_flow station N R hR hN hcls y
  have hin := PFnb.in_flow station N R hN hcls π h1 h2 y
  rw [PFnb.escape_traffic R hR] at hin
  have hofin : ∑' z, raw y z ≠ ⊤ := by
    change ∑' z : (∀ j, S j), ((∑ j, liftRate j (N j).internal y z) +
      (∑ k, ∑ l, ∑' w : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) y w *
        (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) w z) +
      ∑ k, ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) y z +
        liftRate (station k) ((N (station k)).remove k) y z * R.escape k)) ≠ ⊤
    rw [hout]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => (hN j).2.2.2.2.2.1 (y j),
      ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top⟩
  have key := PFnb.diag raw (fun x => ∏ j, π j (x j)) y
    (ENNReal.prod_ne_top fun j _ => hfin j (y j)) hofin (by
      change _ = _ * ∑' z : (∀ j, S j), ((∑ j, liftRate j (N j).internal y z) +
        (∑ k, ∑ l, ∑' w : (∀ j, S j), liftRate (station k) ((N (station k)).remove k) y w *
          (R.probability k l : ℝ≥0∞) * liftRate (station l) ((N (station l)).insert l) w z) +
        ∑ k, ((R.external k : ℝ≥0∞) * liftRate (station k) ((N (station k)).insert k) y z +
          liftRate (station k) ((N (station k)).remove k) y z * R.escape k))
      rw [hout]; exact hin)
  simp only [exitRate, hoff]
  exact key
