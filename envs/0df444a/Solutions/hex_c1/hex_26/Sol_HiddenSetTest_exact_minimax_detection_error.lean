-- Prove2me | solution 1 for HiddenSetTest.exact_minimax_detection_error
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:14:17.455197+00:00
-- url     : https://prove2.me/submissions/20e6d059-1931-4efe-9440-16adc3255c18

import Definitions.hex_9e.hex_97.Def_B66P0101
import Mathlib.Tactic.Ring
open HiddenSetTest
private theorem sizeLayer (M k : ℕ) : (layer M k).card=M.choose k := by simp [layer,Finset.card_powersetCard]
private theorem inLayer {M k : ℕ} (x : Input M) : x ∈ layer M k ↔ x.card=k := by simp [layer]
private theorem skip {M : ℕ} (k : ℕ) (x : Input M) (v : ℝ) :
    (∑ u ∈ layer M k, if Disjoint u x then v else 0)=((M-x.card).choose k:ℝ)*v := by
  classical
  have h : (layer M k).filter (fun u => Disjoint u x) = xᶜ.powersetCard k := by
    ext u; simp [inLayer,Finset.subset_compl_iff_disjoint_right,and_comm]
  rw [←Finset.sum_filter,h,Finset.sum_const,Finset.card_powersetCard,Finset.card_compl]; simp
private def track {M : ℕ} : Tree M → Input M
  | .leaf _ => ∅
  | .ask i _ b => insert i (track b)
private theorem traced {M : ℕ} (d : Tree M) : (track d).card ≤ depth d ∧
    (∀ x, Disjoint x (track d) → miss x d=miss ∅ d) ∧ ∀ x, 0≤miss x d := by
  induction d with
  | leaf p => exact ⟨by simp [track,depth],fun _ _ => rfl,fun _ => p.2.1⟩
  | ask i a b ha hb =>
    refine ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hb.1.trans (le_max_right _ _)) 1),?_,?_⟩
    · intro x h; have hs := Finset.disjoint_insert_right.mp h
      simpa [miss,hs.1] using hb.2.1 x hs.2
    · intro x; simp only [miss]; split <;> first | exact ha.2.2 _ | exact hb.2.2 _
private theorem swapCount (M t q : ℕ) : M.choose t*(M-t).choose q = M.choose q*(M-q).choose t := by
  have a := Nat.choose_mul (n:=M) (k:=q+t) (s:=t) (by omega)
  have b := Nat.choose_mul (n:=M) (k:=q+t) (s:=q) (by omega)
  simpa [Nat.choose_symm_add (a:=q) (b:=t)] using a.symm.trans (by simpa [Nat.choose_symm_add (a:=q) (b:=t)] using b)
private theorem lower {M t q : ℕ} (ht : t≤M) (hq : q≤M) {E : ℝ} (fe : feasible M t q E) :
    ratio M t q/(1+ratio M t q) ≤ E := by
  classical
  obtain ⟨I,s,w,d,hw,_,dep,zerr,perr⟩ := fe
  have R := ratio M t q
  have nr : 0≤ratio M t q := div_nonneg (by positivity) (by positivity)
  have T : 0<(M.choose t:ℝ) := by exact_mod_cast Nat.choose_pos ht
  have Q : 0<(M.choose q:ℝ) := by exact_mod_cast Nat.choose_pos hq
  have cross : ((M-t).choose q:ℝ)*(M.choose t:ℝ) = ((M-q).choose t:ℝ)*(M.choose q:ℝ) := by
    exact_mod_cast ((Nat.mul_comm _ _).trans ((swapCount M t q).trans (Nat.mul_comm _ _)))
  have scale : ratio M t q*(M.choose t:ℝ)=((M-q).choose t:ℝ) := by unfold ratio; field_simp; linarith
  have row (i) (hi : i∈s) : ((M-q).choose t:ℝ)*miss ∅ (d i) ≤ ∑ x ∈ layer M t, miss x (d i) := by
    obtain ⟨card,tr,nonneg⟩ := traced (d i)
    calc
      _ ≤ ((M-(track (d i)).card).choose t:ℝ)*miss ∅ (d i) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose t (Nat.sub_le_sub_left (card.trans (dep i hi)) _)) (nonneg _)
      _ = _ := (skip t (track (d i)) _).symm
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
        split
        · rename_i h; exact (tr x h).ge
        · exact nonneg x
  have lowerSum : ((M-q).choose t:ℝ)*(∑ i ∈ s, w i*miss ∅ (d i)) ≤ (M.choose t:ℝ)*E := by
    calc
      _ = ∑ i ∈ s, w i*(((M-q).choose t:ℝ)*miss ∅ (d i)) := by simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ ∑ i ∈ s, w i*(∑ x ∈ layer M t, miss x (d i)) := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (row i hi) (hw i hi)
      _ = ∑ x ∈ layer M t, ∑ i ∈ s, w i*miss x (d i) := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _x ∈ layer M t, E := Finset.sum_le_sum fun x hx => perr x ((inLayer x).mp hx).ge
      _ = _ := by simp [sizeLayer]
  rw [←scale,mul_assoc,mul_left_comm] at lowerSum
  have h := (le_of_mul_le_mul_left lowerSum T)
  apply (div_le_iff₀ (by linarith : 0<1+ratio M t q)).2
  nlinarith [mul_le_mul_of_nonneg_left zerr nr]
private def zeroLeaf : Set.Icc (0:ℝ) 1 := ⟨0,by simp⟩
private def scan {M : ℕ} (p : Set.Icc (0:ℝ) 1) : List (Fin M) → Tree M
  | [] => .leaf p
  | a::l => .ask a (.leaf zeroLeaf) (scan p l)
private theorem scanned {M : ℕ} (p : Set.Icc (0:ℝ) 1) (l : List (Fin M)) (x : Input M) :
    depth (scan p l)=l.length ∧ miss x (scan p l)=(if Disjoint l.toFinset x then p.val else 0) := by
  induction l with
  | nil => simp [scan,depth,miss]
  | cons i xs ih => simp [scan,miss,depth,ih.1,ih.2,Finset.disjoint_insert_left,zeroLeaf]; by_cases h : i∈x <;> simp [h]
private theorem attained {M t q : ℕ} (hq : q≤M) : feasible M t q (ratio M t q/(1+ratio M t q)) := by
  classical
  let r := ratio M t q
  have hr : 0≤r := by dsimp [r,ratio]; positivity
  have hp : 0<1+r := by linarith
  have Q : 0<(M.choose q:ℝ) := by exact_mod_cast Nat.choose_pos hq
  let p : Set.Icc (0:ℝ) 1 := ⟨1/(1+r),div_nonneg zero_le_one hp.le,(div_le_one hp).2 (by linarith)⟩
  refine ⟨Input M,layer M q,fun _ => 1/(M.choose q:ℝ),fun u => scan p u.toList,fun _ _ => by positivity,?_,?_,?_,?_⟩
  · simp [sizeLayer,Q.ne']
  · intro u hu; simpa [(scanned p u.toList ∅).1] using ((inLayer u).1 hu).le
  · have h (u : Input M) : miss ∅ (scan p u.toList)=p.val := by simp [(scanned p u.toList ∅).2]
    simp_rw [h,←Finset.sum_mul]
    have hw : (∑ _u ∈ layer M q, 1/(M.choose q:ℝ))=1 := by simp [sizeLayer,Q.ne']
    rw [hw,one_mul]; change 1-1/(1+r) ≤ r/(1+r); field_simp; linarith
  · intro x hx
    rw [←Finset.mul_sum]; simp_rw [(scanned p _ x).2,Finset.toList_toFinset]; rw [skip]
    have hc : ((M-x.card).choose q:ℝ) ≤ ((M-t).choose q:ℝ) := by exact_mod_cast Nat.choose_le_choose q (Nat.sub_le_sub_left hx M)
    calc
      _ ≤ (1/(M.choose q:ℝ))*(((M-t).choose q:ℝ)*p.val) := by gcongr
      _ = _ := by change 1/(M.choose q:ℝ)*(_*(1/(1+r)))=r/(1+r); dsimp [r,ratio]; ring

theorem solution (M t q : ℕ) (_ht0 : 0<t) (ht : t≤M) (hq : q≤M) :
    IsLeast {E : ℝ | HiddenSetTest.feasible M t q E} (HiddenSetTest.ratio M t q/(1+HiddenSetTest.ratio M t q)) ∧
      (HiddenSetTest.feasible M t q (1/3) ↔ HiddenSetTest.ratio M t q ≤ 1/2) := by
  have att := attained (M:=M) (t:=t) hq
  have hr : 0≤ratio M t q := div_nonneg (by positivity) (by positivity)
  have hp : 0<1+ratio M t q := by linarith
  refine ⟨⟨att,fun _ h => lower ht hq h⟩,?_⟩
  constructor
  · intro h; have he := (div_le_iff₀ hp).mp (lower ht hq h); linarith
  · intro h; have he : ratio M t q/(1+ratio M t q) ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
    obtain ⟨I,s,w,d,hw,hs,dep,zz,pp⟩ := att
    exact ⟨I,s,w,d,hw,hs,dep,zz.trans he,fun x hx => (pp x hx).trans he⟩
