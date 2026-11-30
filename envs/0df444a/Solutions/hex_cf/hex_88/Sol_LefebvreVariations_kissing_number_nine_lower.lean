-- Prove2me | solution 1 for LefebvreVariations.kissing_number_nine_lower
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T00:13:21.356216+00:00
-- url     : https://prove2.me/submissions/e4da4d56-b14a-4f2d-b87b-f393d9b7778d

import Mathlib
import Definitions.hex_77.hex_0a.Def_KissingNumber
open KissingNumber
open scoped InnerProductSpace

noncomputable def ι {d : ℕ} (N : ℕ) (v : Fin d → ℤ) : Ambient d :=
  (Real.sqrt N)⁻¹ • (WithLp.toLp 2 (fun i => (v i : ℝ)))

lemma ι_inner {d : ℕ} (N : ℕ) (hN : 0 < N) (v w : Fin d → ℤ) :
    ⟪ι N v, ι N w⟫_ℝ = ((∑ i, v i * w i : ℤ) : ℝ) / N := by
  have hs : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simp only [ι, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← hs]; ring

lemma ι_norm {d : ℕ} (N : ℕ) (hN : 0 < N) (v : Fin d → ℤ) (hv : ∑ i, v i * v i = N) :
    ‖ι N v‖ = 1 := by
  have h := ι_inner N hN v v
  rw [hv, real_inner_self_eq_norm_sq] at h
  push_cast at h
  rw [div_self (by exact_mod_cast hN.ne')] at h
  have := norm_nonneg (ι N v)
  nlinarith [sq_nonneg (‖ι N v‖ - 1)]

lemma ι_inj {d : ℕ} (N : ℕ) (hN : 0 < N) : Function.Injective (ι (d := d) N) := by
  intro v w h
  have hc : (Real.sqrt N)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))
  simp only [ι] at h
  have h2 := smul_right_injective _ hc h
  funext i
  have := congrArg (fun x : Ambient d => x i) h2
  simp at this
  exact_mod_cast this

theorem kiss_of (d N : ℕ) (hN : 0 < N) (S : List (Fin d → ℤ))
    (hnorm : ∀ v ∈ S, ∑ i, v i * v i = N)
    (hinner : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 * ∑ i, v i * w i ≤ N)
    (hnodup : S.Nodup) : (S.length : ℕ∞) ≤ kissingNumber d := by
  classical
  let C : KissingConfig d :=
    { points := (S.map (ι N)).toFinset
      unit_norm := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact ι_norm N hN v (hnorm v hv)
      inner_le := by
        intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [ι_inner N hN, div_le_iff₀ (by exact_mod_cast hN)]
        have := hinner v hv w hw (fun h => hxy (by rw [h]))
        have : (2 : ℝ) * ((∑ i, v i * w i : ℤ) : ℝ) ≤ N := by exact_mod_cast this
        linarith }
  have hcard : C.points.card = S.length := by
    show (S.map (ι N)).toFinset.card = S.length
    rw [List.toFinset_card_of_nodup (hnodup.map (ι_inj N hN)), List.length_map]
  rw [← hcard]
  exact le_iSup (fun C : KissingConfig d => (C.points.card : ℕ∞)) C


def CL : List ℕ := [976564, 976560, 976572, 976552, 976612, 976512, 976812, 976312, 977812, 975312, 982812, 970312, 1007812, 945312, 1132812, 820312, 1757812, 195312, 1070318, 1070316, 1070308, 1070306, 1039068, 1039066, 1039058, 1039056, 914068, 914066, 914058, 914056, 882818, 882816, 882808, 882806, 1058442, 1058432, 1057192, 1057182, 1052192, 1052182, 1050942, 1050932, 902192, 902182, 900942, 900932, 895942, 895932, 894692, 894682, 1073562, 1073312, 1067312, 1067062, 1042312, 1042062, 1036062, 1035812, 917312, 917062, 911062, 910812, 886062, 885812, 879812, 879562, 1367218, 1367216, 1367208, 1367206, 1367168, 1367166, 1367158, 1367156, 585968, 585966, 585958, 585956, 585918, 585916, 585908, 585906, 980462, 980412, 980212, 980162, 979212, 979162, 978962, 978912, 974212, 974162, 973962, 973912, 972962, 972912, 972712, 972662, 1461562, 1460312, 1430312, 1429062, 1305312, 1304062, 1274062, 1272812, 680312, 679062, 649062, 647812, 524062, 522812, 492812, 491562, 1367942, 1367932, 1367692, 1367682, 1366692, 1366682, 1366442, 1366432, 586692, 586682, 586442, 586432, 585442, 585432, 585192, 585182, 1385942, 1385932, 1379692, 1379682, 1354692, 1354682, 1348442, 1348432, 604692, 604682, 598442, 598432, 573442, 573432, 567192, 567182, 1054842, 1054832, 1054792, 1054782, 1054592, 1054582, 1054542, 1054532, 898592, 898582, 898542, 898532, 898342, 898332, 898292, 898282, 979818, 979816, 979808, 979806, 979568, 979566, 979558, 979556, 973568, 973566, 973558, 973556, 973318, 973316, 973308, 973306, 992842, 992832, 992792, 992782, 991592, 991582, 991542, 991532, 961592, 961582, 961542, 961532, 960342, 960332, 960292, 960282, 1445438, 1445436, 1445188, 1445186, 1289188, 1289186, 1288938, 1288936, 664188, 664186, 663938, 663936, 507938, 507936, 507688, 507686, 1382962, 1382912, 1382712, 1382662, 1351712, 1351662, 1351462, 1351412, 601712, 601662, 601462, 601412, 570462, 570412, 570212, 570162, 992938, 992936, 992688, 992686, 991688, 991686, 991438, 991436, 961688, 961686, 961438, 961436, 960438, 960436, 960188, 960186, 1055338, 1055336, 1055288, 1055286, 1054088, 1054086, 1054038, 1054036, 899088, 899086, 899038, 899036, 897838, 897836, 897788, 897786, 995338, 995336, 995288, 995286, 989088, 989086, 989038, 989036, 964088, 964086, 964038, 964036, 957838, 957836, 957788, 957786, 1370938, 1370936, 1369688, 1369686, 1364688, 1364686, 1363438, 1363436, 589688, 589686, 588438, 588436, 583438, 583436, 582188, 582186, 1448462, 1448412, 1442212, 1442162, 1292212, 1292162, 1285962, 1285912, 667212, 667162, 660962, 660912, 510962, 510912, 504712, 504662]

def dg (c k : ℕ) : ℕ := c / 5 ^ k % 5

def toF (c : ℕ) : Fin 9 → ℤ := fun k => (dg c k.val : ℤ) - 2

def natCheck (a b : ℕ) : Bool := decide (2 * (dg a 0 * dg b 0 + dg a 1 * dg b 1 + dg a 2 * dg b 2 + dg a 3 * dg b 3 + dg a 4 * dg b 4 + dg a 5 * dg b 5 + dg a 6 * dg b 6 + dg a 7 * dg b 7 + dg a 8 * dg b 8) + 72 ≤ 4 + 4 * (dg a 0 + dg a 1 + dg a 2 + dg a 3 + dg a 4 + dg a 5 + dg a 6 + dg a 7 + dg a 8) + 4 * (dg b 0 + dg b 1 + dg b 2 + dg b 3 + dg b 4 + dg b 5 + dg b 6 + dg b 7 + dg b 8))

def dotD (v w : Fin 9 → ℤ) : ℤ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 + v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7 + v 8 * w 8

lemma dotD_eq (v w : Fin 9 → ℤ) : dotD v w = ∑ i, v i * w i := by
  simp [dotD, Fin.sum_univ_succ]; ring

def pairOK : List (Fin 9 → ℤ) → Bool
  | [] => true
  | a :: r => r.all (fun b => decide (2 * dotD a b ≤ 4)) && pairOK r

lemma pairOK_spec : ∀ l, pairOK l = true → l.Pairwise (fun a b => 2 * dotD a b ≤ 4) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (ih h.2)

def CF : List (Fin 9 → ℤ) := CL.map toF

def pairN : List ℕ → Bool
  | [] => true
  | a :: r => r.all (fun b => natCheck a b) && pairN r

lemma pairN_spec : ∀ l, pairN l = true → l.Pairwise (fun a b => natCheck a b = true) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    simp only [pairN, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

lemma natCheck_spec (a b : ℕ) (h : natCheck a b = true) : 2 * dotD (toF a) (toF b) ≤ 4 := by
  simp only [natCheck, decide_eq_true_eq] at h
  simp only [dotD, toF, show (((0 : Fin 9) : ℕ)) = 0 from rfl, show (((1 : Fin 9) : ℕ)) = 1 from rfl, show (((2 : Fin 9) : ℕ)) = 2 from rfl, show (((3 : Fin 9) : ℕ)) = 3 from rfl, show (((4 : Fin 9) : ℕ)) = 4 from rfl, show (((5 : Fin 9) : ℕ)) = 5 from rfl, show (((6 : Fin 9) : ℕ)) = 6 from rfl, show (((7 : Fin 9) : ℕ)) = 7 from rfl, show (((8 : Fin 9) : ℕ)) = 8 from rfl]
  have h' : ((2 * (dg a 0 * dg b 0 + dg a 1 * dg b 1 + dg a 2 * dg b 2 + dg a 3 * dg b 3 + dg a 4 * dg b 4 + dg a 5 * dg b 5 + dg a 6 * dg b 6 + dg a 7 * dg b 7 + dg a 8 * dg b 8) + 72 : ℕ) : ℤ) ≤ ((4 + 4 * (dg a 0 + dg a 1 + dg a 2 + dg a 3 + dg a 4 + dg a 5 + dg a 6 + dg a 7 + dg a 8) + 4 * (dg b 0 + dg b 1 + dg b 2 + dg b 3 + dg b 4 + dg b 5 + dg b 6 + dg b 7 + dg b 8) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

lemma CL_pairs : pairN CL = true := by decide +kernel

lemma CF_pairs' : CF.Pairwise (fun a b => 2 * dotD a b ≤ 4) := by
  unfold CF
  rw [List.pairwise_map]
  exact (pairN_spec CL CL_pairs).imp (fun h => natCheck_spec _ _ h)

lemma CF_len : CF.length = 306 := by decide +kernel
lemma CF_norm : CF.all (fun v => dotD v v == 4) = true := by decide +kernel

theorem solution : (306 : ℕ∞) ≤ kissingNumber 9 := by
  have hp := CF_pairs'
  have hsym : Symmetric (fun a b : Fin 9 → ℤ => 2 * dotD a b ≤ 4) := by
    intro a b h; simp only [dotD] at h ⊢; linarith
  have hnorm : ∀ v ∈ CF, ∑ i, v i * v i = 4 := by
    intro v hv
    have := List.all_eq_true.mp CF_norm v hv
    rw [← dotD_eq]; simpa using this
  have hnodup : CF.Nodup := by
    refine hp.imp_of_mem ?_
    intro a b ha _ hab heq
    subst heq
    have := hnorm a ha
    rw [← dotD_eq] at this
    omega
  haveI : Std.Symm (fun a b : Fin 9 → ℤ => 2 * dotD a b ≤ 4) := ⟨fun a b h => hsym h⟩
  have h := kiss_of 9 4 (by norm_num) CF hnorm (fun v hv w hw hvw => by
    rw [← dotD_eq]; exact hp.forall hv hw hvw) hnodup
  rw [CF_len] at h
  exact_mod_cast h
