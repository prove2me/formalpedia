-- Prove2me | solution 1 for sharp_global_curvature_for_box_constrained_quadratic_value
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:39:50.989901+00:00
-- url     : https://prove2.me/submissions/2f70272b-ce63-4268-8d5a-97b4cf91e18a

import Definitions.hex_68.hex_e4.Def_B66S0303
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace S0303

noncomputable section

variable {ι : Type*} [Fintype ι] (b : Box ι)

private theorem freeBounds (s : ℝ) (i : ι) : b.l i≤clip b s i ∧ clip b s i≤b.u i := by
  unfold clip
  exact ⟨le_min (b.le i) (le_max_left _ _),min_le_left _ _⟩

private theorem affineLow (s : ℝ) (i : ι) :
    b.center i+s/b.a i≤b.l i ↔ s≤leftKnee b i := by
  rw [←le_sub_iff_add_le',div_le_iff₀ (b.apos i),leftKnee,mul_comm]

private theorem affineHigh (s : ℝ) (i : ι) :
    b.u i≤b.center i+s/b.a i ↔ rightKnee b i≤s := by
  rw [←sub_le_iff_le_add',le_div_iff₀ (b.apos i),rightKnee,mul_comm]

private theorem atLow (s : ℝ) (i : ι) (h : s≤leftKnee b i) : clip b s i=b.l i := by
  unfold clip
  rw [max_eq_left ((affineLow b s i).2 h),min_eq_right (b.le i)]

private theorem atHigh (s : ℝ) (i : ι) (h : rightKnee b i≤s) : clip b s i=b.u i := by
  unfold clip
  exact min_eq_left ((affineHigh b s i).2 h |>.trans (le_max_right _ _))

private theorem atMiddle (s : ℝ) (i : ι) (lo : leftKnee b i≤s) (hi : s≤rightKnee b i) :
    clip b s i=b.center i+s/b.a i := by
  have L : b.l i≤b.center i+s/b.a i := by
    rw [←sub_le_iff_le_add',le_div_iff₀ (b.apos i)]
    simpa [leftKnee,mul_comm] using lo
  have U : b.center i+s/b.a i≤b.u i := by
    rw [←le_sub_iff_add_le',div_le_iff₀ (b.apos i)]
    simpa [rightKnee,mul_comm] using hi
  simp [clip,max_eq_right L,min_eq_right U]

private theorem distSign (s : ℝ) (i : ι) (y : ℝ) (lo : b.l i≤y) (hi : y≤b.u i) :
    0≤(b.a i*(clip b s i-b.center i)-s)*(y-clip b s i) := by
  by_cases l : s≤leftKnee b i
  · rw [atLow b s i l]
    exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr lo)
  by_cases u : rightKnee b i≤s
  · rw [atHigh b s i u]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u) (sub_nonpos.mpr hi)
  · rw [atMiddle b s i (le_of_not_ge l) (le_of_not_ge u)]
    have E : b.a i*(b.center i+s/b.a i-b.center i)-s=0 := by field_simp [(b.apos i).ne']; ring
    rw [E,zero_mul]

private theorem clippedOptimal (s : ℝ) (y : ι→ℝ) (hy : ∀ i,b.l i≤y i ∧ y i≤b.u i) :
    cost b (clip b s)+s*(total b y-total b (clip b s))≤cost b y := by
  have H (i : ι) : b.w i*b.a i*(clip b s i-b.center i)^2/2+s*(b.w i*y i-b.w i*clip b s i)≤
      b.w i*b.a i*(y i-b.center i)^2/2 := by
    have p := mul_nonneg (b.wpos i).le (distSign b s i (y i) (hy i).1 (hy i).2)
    have q : 0≤b.w i*b.a i*(y i-clip b s i)^2 := mul_nonneg (mul_nonneg (b.wpos i).le (b.apos i).le) (sq_nonneg _)
    nlinarith only [p,q]
  unfold cost total
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => H i)

private theorem valueAt (s : ℝ) : value b (total b (clip b s))=cost b (clip b s) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨clip b s,fun i => freeBounds b s i,rfl,rfl⟩,?_⟩
  rintro z ⟨y,hy,hm,rfl⟩
  simpa [hm] using clippedOptimal b s y hy

private theorem totalBounds (s : ℝ) : total b (clip b s)∈targets b := by
  constructor
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (freeBounds b s i).1 (b.wpos i).le)
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (freeBounds b s i).2 (b.wpos i).le)

private theorem covers {m : ℝ} (hm : m∈targets b) : ∃ s, total b (clip b s)=m := by
  let R : ℝ := 1+(∑ i, (|leftKnee b i|+|rightKnee b i|))
  have Rpos : 0<R := by unfold R; positivity
  have lt (i : ι) : -R≤leftKnee b i := by
    have M := Finset.single_le_sum (f:=fun i => |leftKnee b i|+|rightKnee b i|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have p := abs_nonneg (rightKnee b i)
    have q := neg_abs_le (leftKnee b i)
    dsimp [R]; linarith
  have ut (i : ι) : rightKnee b i≤R := by
    have M := Finset.single_le_sum (f:=fun i => |leftKnee b i|+|rightKnee b i|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have p := abs_nonneg (leftKnee b i)
    have q := le_abs_self (rightKnee b i)
    dsimp [R]; linarith
  have lc : clip b (-R)=b.l := funext (fun i => atLow b _ i (lt i))
  have uc : clip b R=b.u := funext (fun i => atHigh b _ i (ut i))
  have con : Continuous (fun s : ℝ => total b (clip b s)) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (continuous_const.min (continuous_const.max
      (continuous_const.add (continuous_id.div_const _))))
  have e : m∈Set.Icc (total b (clip b (-R))) (total b (clip b R)) := by simpa [lc,uc,targets] using hm
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -R≤R by linarith) con.continuousOn e
  exact ⟨s,hs⟩

private noncomputable def knees : Finset ℝ :=
  Finset.univ.image (leftKnee b) ∪ Finset.univ.image (rightKnee b)

private noncomputable def between (s t : ℝ) : Finset ℝ := (knees b).filter fun z => s<z ∧ z<t

private theorem memBetween {s t z : ℝ} : z∈between b s t ↔ z∈knees b ∧ s<z ∧ z<t :=
  Finset.mem_filter

private theorem loKnee (i : ι) : leftKnee b i∈knees b := by simp [knees]
private theorem hiKnee (i : ι) : rightKnee b i∈knees b := by simp [knees]

private theorem localCoordinate {s t : ℝ} (st : s≤t) (h : between b s t=∅) (i : ι) :
    (clip b t i-clip b s i=(b.a i)⁻¹*(t-s) ∧ b.a i*(clip b s i-b.center i)=s ∧ i∈active b s) ∨
    (clip b t i=clip b s i ∧ i∉active b s) := by
  have missing (k : ℝ) (hₖ : k∈knees b) (a : s<k) : t≤k := by
    by_contra! e
    have X := (memBetween b).2 ⟨hₖ,a,e⟩
    simp [h] at X
  by_cases a : s<leftKnee b i
  · right
    exact ⟨(atLow b t i (missing _ (loKnee b i) a)).trans (atLow b s i a.le).symm,
      by simp [active,not_le_of_gt a]⟩
  by_cases d : rightKnee b i≤s
  · right
    exact ⟨(atHigh b t i (d.trans st)).trans (atHigh b s i d).symm,by simp [active,not_lt_of_ge d]⟩
  · left
    have a' : leftKnee b i≤s := le_of_not_gt a
    have d' : s<rightKnee b i := lt_of_not_ge d
    have t' := missing _ (hiKnee b i) d'
    rw [atMiddle b t i (a'.trans st) t',atMiddle b s i a' d'.le]
    refine ⟨?_,?_,by simp [active,a',d']⟩ <;> (field_simp [(b.apos i).ne']; ring)

private theorem rateNonneg (s : ℝ) : 0≤slope b s :=
  Finset.sum_nonneg (fun i _ => div_nonneg (b.wpos i).le (b.apos i).le)

private theorem localExact {s t : ℝ} (st : s≤t) (h : between b s t=∅) :
    total b (clip b t) - total b (clip b s) = slope b s*(t-s) ∧
    cost b (clip b t) - cost b (clip b s) =
      slope b s * (s*(t-s)+(t-s)^2/2) := by
  classical
  have Q (i : ι) : b.w i*clip b t i-b.w i*clip b s i=
      if i∈active b s then b.w i/b.a i*(t-s) else 0 := by
    rcases localCoordinate b st h i with ⟨e,_,a⟩|⟨e,a⟩
    · rw [if_pos a,←mul_sub,e,div_eq_mul_inv,mul_assoc]
    · simp [e,a]
  have E (i : ι) : b.w i*b.a i*(clip b t i-b.center i)^2/2-
      b.w i*b.a i*(clip b s i-b.center i)^2/2=
        if i∈active b s then b.w i/b.a i*(s*(t-s)+(t-s)^2/2) else 0 := by
    rcases localCoordinate b st h i with ⟨e,stat,a⟩|⟨e,a⟩
    · have et : clip b t i=clip b s i+(b.a i)⁻¹*(t-s) := by linarith
      have es : clip b s i-b.center i=s/b.a i := (eq_div_iff (b.apos i).ne').mpr (by simpa [mul_comm] using stat)
      have eft : clip b t i-b.center i=s/b.a i+(b.a i)⁻¹*(t-s) := by rw [et]; linarith
      rw [if_pos a,es,eft]
      field_simp [(b.apos i).ne']; ring
    · simp [e,a]
  have A : (Finset.univ.filter (fun i => i∈active b s))=active b s := by ext; simp
  constructor
  · unfold total slope
    rw [←Finset.sum_sub_distrib]
    simp only [Q,←Finset.sum_filter,A,Finset.sum_mul]
  · unfold cost slope
    rw [←Finset.sum_sub_distrib]
    simp only [E,←Finset.sum_filter,A,Finset.sum_mul]

private theorem existsRate (nd : total b b.l<total b b.u) :
    ∃ C : ℝ, 0<C ∧ IsGreatest (Set.range (slope b)) C := by
  classical
  let S : Finset ℝ := ((Finset.univ : Finset (Finset ι)).image
    (fun A => ∑ i∈A,b.w i/b.a i)).filter (fun C => C∈Set.range (slope b))
  have m (C : ℝ) : C∈S ↔ C∈Set.range (slope b) := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,?_⟩
    rintro ⟨t,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨active b t,Finset.mem_univ _,rfl⟩,⟨t,rfl⟩⟩
  have ne : S.Nonempty := ⟨slope b 0,(m _).2 ⟨0,rfl⟩⟩
  have ha : IsGreatest (Set.range (slope b)) (S.max' ne) :=
    ⟨(m _).1 (S.max'_mem ne),fun x h => S.le_max' x ((m _).2 h)⟩
  have pos : ∃ i, b.l i<b.u i := by
    by_contra! z
    have E : b.l=b.u := funext (fun i => le_antisymm (b.le i) (z i))
    rw [E] at nd
    exact (lt_irrefl _ nd)
  obtain ⟨i,lt⟩ := pos
  have h : i∈active b (leftKnee b i) := by
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,le_refl]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right lt _) (b.apos i)
  have H : b.w i/b.a i≤slope b (leftKnee b i) :=
    Finset.single_le_sum (fun j _ => div_nonneg (b.wpos j).le (b.apos j).le) h
  exact ⟨_,(div_pos (b.wpos i) (b.apos i)).trans_le (H.trans (ha.2 ⟨_,rfl⟩)),ha⟩

private def M (s : ℝ) : ℝ := total b (clip b s)
private def G (C s : ℝ) : ℝ := C*cost b (clip b s)-(M b s)^2/2
private def subSlope (C s : ℝ) : ℝ := C*s-M b s

private def Good (C s t : ℝ) : Prop :=
  M b s≤M b t ∧ subSlope b C s≤subSlope b C t ∧
  subSlope b C s * (M b t-M b s)≤G b C t-G b C s ∧
  G b C t-G b C s≤subSlope b C t * (M b t-M b s)

private theorem goodLocal {C s t : ℝ} (st : s≤t) (D : slope b s≤C) (h : between b s t=∅) : Good b C s t := by
  obtain ⟨H,K⟩ := localExact b st h
  change M b t-M b s=slope b s*(t-s) at H
  have NN := mul_nonneg (rateNonneg b s) (sub_nonneg.mpr st)
  have NS := mul_nonneg (sub_nonneg.mpr D) (sub_nonneg.mpr st)
  have R : 0≤slope b s*(C-slope b s)*(t-s)^2 :=
    mul_nonneg (mul_nonneg (rateNonneg b s) (sub_nonneg.mpr D)) (sq_nonneg _)
  have E1 : G b C t-G b C s-subSlope b C s*(M b t-M b s)=slope b s*(C-slope b s)*(t-s)^2/2 := by
    unfold G subSlope
    have C' : M b t=M b s+slope b s*(t-s) := by linarith
    rw [C']
    linear_combination C*K
  have E2 : subSlope b C t*(M b t-M b s)-(G b C t-G b C s)=slope b s*(C-slope b s)*(t-s)^2/2 := by
    unfold G subSlope
    have C' : M b t=M b s+slope b s*(t-s) := by linarith
    rw [C']
    linear_combination -C*K
  exact ⟨by linarith,by unfold subSlope; nlinarith only [H,NS],by linarith,by linarith⟩

private theorem goodJoin {C s z t : ℝ} (a : Good b C s z) (d : Good b C z t) : Good b C s t := by
  obtain ⟨m₁,p₁,g₁,j₁⟩ := a
  obtain ⟨m₂,p₂,g₂,j₂⟩ := d
  have E := mul_nonneg (sub_nonneg.mpr p₁) (sub_nonneg.mpr m₂)
  have F := mul_nonneg (sub_nonneg.mpr p₂) (sub_nonneg.mpr m₁)
  exact ⟨m₁.trans m₂,p₁.trans p₂,by nlinarith only [E,g₁,g₂],by nlinarith only [F,j₁,j₂]⟩

private theorem goodGlobal {C : ℝ} (bound : ∀ s, slope b s≤C) (s t : ℝ) (st : s≤t) : Good b C s t := by
  let n := (between b s t).card
  suffices H : ∀ n : ℕ, ∀ s t, s≤t → (between b s t).card=n → Good b C s t by exact H n s t st rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro u v uv card
    by_cases e : between b u v=∅
    · exact goodLocal b uv (bound u) e
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr e
    obtain ⟨kz,uz,zv⟩ := (memBetween b).1 hz
    have ll : between b u z ⊂ between b u v := by
      refine ⟨?_,?_⟩
      · intro x hx
        obtain ⟨kx,ux,xz⟩ := (memBetween b).1 hx
        exact (memBetween b).2 ⟨kx,ux,xz.trans zv⟩
      · intro H
        exact (lt_irrefl z ((memBetween b).1 (H hz)).2.2)
    have rr : between b z v ⊂ between b u v := by
      refine ⟨?_,?_⟩
      · intro x hx
        obtain ⟨kx,zx,xv⟩ := (memBetween b).1 hx
        exact (memBetween b).2 ⟨kx,uz.trans zx,xv⟩
      · intro H
        exact (lt_irrefl z ((memBetween b).1 (H hz)).2.1)
    exact goodJoin b (IH _ ((Finset.card_lt_card ll).trans_eq card) u z uz.le rfl)
      (IH _ ((Finset.card_lt_card rr).trans_eq card) z v zv.le rfl)

private theorem support {C : ℝ} (bound : ∀ s, slope b s≤C) (s t : ℝ) :
    G b C s+subSlope b C s*(M b t-M b s)≤G b C t := by
  rcases le_total s t with h|h
  · have H := (goodGlobal b bound s t h).2.2.1
    linarith
  · have H := (goodGlobal b bound t s h).2.2.2
    nlinarith only [H]

private theorem globallyConvex {C : ℝ} (pos : 0<C) (bound : ∀ s, slope b s≤C) :
    1/C∈admissibleCurvatures b := by
  change ConvexOn ℝ (targets b) (fun m => value b m-(1/C)*m^2/2)
  have cv : Convex ℝ (targets b) := convex_Icc _ _
  refine ⟨cv,?_⟩
  intro x hx y hy p q p0 q0 sum
  obtain ⟨r,hr⟩ := covers b hx
  obtain ⟨s,hs⟩ := covers b hy
  obtain ⟨t,ht⟩ := covers b (cv hx hy p0 q0 sum)
  change M b r=x at hr
  change M b s=y at hs
  change M b t=p*x+q*y at ht
  have eq (j : ℝ) : G b C j = C*(value b (M b j)-(1/C)*(M b j)^2/2) := by
    unfold G M
    rw [valueAt b j]
    field_simp [pos.ne']
  have H := support b bound t r
  have J := support b bound t s
  rw [eq t,eq r,ht,hr] at H
  rw [eq t,eq s,ht,hs] at J
  have h0 := mul_le_mul_of_nonneg_left H p0
  have j0 := mul_le_mul_of_nonneg_left J q0
  have E : p*(x-(p*x+q*y))+q*(y-(p*x+q*y))=0 := by linear_combination -(p*x+q*y)*sum
  have lower : C*(value b (p*x+q*y)-(1/C)*(p*x+q*y)^2/2) ≤
      C*(p*(value b x-(1/C)*x^2/2)+q*(value b y-(1/C)*y^2/2)) := by
    have cc := congrArg (fun z : ℝ => z*(C*(value b (p*x+q*y)-(1/C)*(p*x+q*y)^2/2))) sum
    have dd := congrArg (fun z : ℝ => subSlope b C t*z) E
    nlinarith only [h0,j0,cc,dd]
  exact le_of_mul_le_mul_left lower pos

private theorem sharp {C : ℝ} (cp : 0<C) {s : ℝ} (rate : slope b s=C) {μ : ℝ}
    (A : μ∈admissibleCurvatures b) : μ≤1/C := by
  classical
  let P := (knees b).filter (fun k => s<k)
  have activeN : (active b s).Nonempty := by
    by_contra! h
    have hc : C=0 := by rw [←rate,slope,h,Finset.sum_empty]
    linarith
  obtain ⟨i,hi⟩ := activeN
  have hi' : s<rightKnee b i := ((Finset.mem_filter.mp hi).2).2
  have PN : P.Nonempty := ⟨rightKnee b i,Finset.mem_filter.mpr ⟨hiKnee b i,hi'⟩⟩
  let v := P.min' PN
  have hv := Finset.min'_mem P PN
  have sv : s<v := (Finset.mem_filter.mp hv).2
  let j := (s+v)/2
  have sj : s≤j := by dsimp [j]; linarith
  have jv : j≤v := by dsimp [j]; linarith
  have no (t : ℝ) (ht : t≤v) : between b s t=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨K,sk,kt⟩ := (memBetween b).1 hk
    have hf : k∈P := Finset.mem_filter.mpr ⟨K,sk⟩
    exact (lt_irrefl v ((Finset.min'_le P k hf).trans_lt (kt.trans_le ht)))
  obtain ⟨M1,K1⟩ := localExact b sv.le (no v le_rfl)
  obtain ⟨M2,K2⟩ := localExact b sj (no j jv)
  rw [rate] at M1 K1 M2 K2
  change M b v-M b s=C*(v-s) at M1
  change M b j-M b s=C*(j-s) at M2
  have mid : (1/2:ℝ)*M b s+(1/2:ℝ)*M b v=M b j := by
    dsimp [j] at M2
    linarith
  have P' : ConvexOn ℝ (targets b) (fun m => value b m-μ*m^2/2) := A
  have H := P'.2 (totalBounds b s) (totalBounds b v) (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  change value b ((1/2:ℝ)*M b s+(1/2:ℝ)*M b v)-μ*((1/2:ℝ)*M b s+(1/2:ℝ)*M b v)^2/2 ≤
    (1/2:ℝ)*(value b (M b s)-μ*(M b s)^2/2)+(1/2:ℝ)*(value b (M b v)-μ*(M b v)^2/2) at H
  rw [mid] at H
  simp only [M,valueAt] at H
  have H' : 0≤C*(1-C*μ)*(v-s)^2/8 := by
    have m1 : M b v=M b s+C*(v-s) := by linarith
    have m2 : M b j=M b s+C*((v-s)/2) := by dsimp [j] at M2; linarith
    have k1 : cost b (clip b v)=cost b (clip b s)+C*(s*(v-s)+(v-s)^2/2) := by linarith
    have k2 : cost b (clip b j)=cost b (clip b s)+C*(s*((v-s)/2)+((v-s)/2)^2/2) := by
      convert (eq_add_of_sub_eq K2) using 1 <;> (dsimp [j]; ring)
    change cost b (clip b j)-μ*(M b j)^2/2 ≤
      (1/2:ℝ)*(cost b (clip b s)-μ*(M b s)^2/2)+(1/2:ℝ)*(cost b (clip b v)-μ*(M b v)^2/2) at H
    rw [m1,m2,k1,k2] at H
    nlinarith only [H]
  apply (le_div_iff₀ cp).2
  have e : 0<C*(v-s)^2/8 := by positivity
  have H'' : 0≤(1-C*μ)*(C*(v-s)^2/8) := by convert H' using 1; ring
  have z := nonneg_of_mul_nonneg_left H'' e
  nlinarith only [z]

end
end S0303

open S0303

theorem solution {ι : Type*} [Fintype ι] (b : Box ι) (nondegenerate : total b b.l<total b b.u) :
    ∃ C : ℝ, 0<C ∧ IsGreatest (Set.range (slope b)) C ∧ IsGreatest (admissibleCurvatures b) (1/C) := by
  obtain ⟨C,cp,gm⟩ := S0303.existsRate b nondegenerate
  obtain ⟨s,rate⟩ := gm.1
  exact ⟨C,cp,gm,⟨S0303.globallyConvex b cp (fun t => gm.2 ⟨t,rfl⟩),
    fun _ h => S0303.sharp b cp rate h⟩⟩
