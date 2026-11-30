-- Prove2me | solution 1 for box_monotonicity_iff_principal_responses_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:43:03.569209+00:00
-- url     : https://prove2.me/submissions/b71dc03e-40e0-4a38-b055-ed08cb5fc75a

import Definitions.hex_f3.hex_24.Def_B66S0302

open scoped BigOperators
noncomputable section

namespace QuadraticBox

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem dot_swap (x y : Vec ι) : dot x y=dot y x := by
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem dot_add (x y z : Vec ι) : dot (x+y) z=dot x z+dot y z := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem dot_scale (s : ℝ) (x y : Vec ι) : dot (s • x) y=s*dot x y := by
  simp [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem dot_zero (x : Vec ι) : dot 0 x=0 := by simp [dot]

private theorem dot_neg (x y : Vec ι) : dot (-x) y= -dot x y := by simp [dot,neg_mul,Finset.sum_neg_distrib]

private theorem dot_sub (x y z : Vec ι) : dot (x-y) z=dot x z-dot y z := by
  simp [sub_eq_add_neg,dot_add,dot_neg]

private theorem map_add (H : Mat ι) (x y : Vec ι) : mulVec H (x+y)=mulVec H x+mulVec H y := by
  funext i
  simp [mulVec,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem map_scale (H : Mat ι) (s : ℝ) (x : Vec ι) : mulVec H (s • x)=s • mulVec H x := by
  funext i
  simp [mulVec,Pi.smul_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum]

private theorem map_sub (H : Mat ι) (x y : Vec ι) : mulVec H (x-y)=mulVec H x-mulVec H y := by
  funext i
  simp [mulVec,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem map_zero (H : Mat ι) : mulVec H 0=0 := by funext i; simp [mulVec]

private theorem symmetric_pair (H : Mat ι) (pd : Positive H) (x y : Vec ι) :
    dot x (mulVec H y)=dot y (mulVec H x) := by
  unfold dot mulVec
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pd.symmetric j i]; ring

private theorem energy_nonneg (H : Mat ι) (pd : Positive H) (x : Vec ι) : 0≤dot x (mulVec H x) := by
  by_cases h : x=0
  · simp [h,dot_zero]
  · exact (pd.strict x h).le

private theorem energy_zero (H : Mat ι) (pd : Positive H) {x : Vec ι} (h : dot x (mulVec H x)=0) : x=0 := by
  by_contra ne
  exact (pd.strict x ne).ne' h

private theorem objective_delta (H : Mat ι) (pd : Positive H) (c x d : Vec ι) (s : ℝ) :
    objective H c (x+s • d)-objective H c x =
      s*dot d (mulVec H x+c)+s^2*dot d (mulVec H d)/2 := by
  have right_add (a b c : Vec ι) : dot a (b+c)=dot a b+dot a c := by
    rw [dot_swap a, dot_add, dot_swap b, dot_swap c]
  have right_mul (a b : Vec ι) : dot a (s • b)=s*dot a b := by
    rw [dot_swap a,dot_scale,dot_swap b]
  unfold objective
  rw [map_add,map_scale]
  simp only [dot_add,dot_scale,right_add,right_mul]
  rw [symmetric_pair H pd x d,dot_swap c d]
  ring

private theorem response_unique {H : Mat ι} {w : Vec ι} (pd : Positive H) {S : Finset ι} {x y : Vec ι}
    (hx : response H w S x) (hy : response H w S y) : x=y := by
  apply sub_eq_zero.mp
  apply energy_zero H pd
  unfold dot
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i∈S
  · simp [map_sub,hx.2 i h,hy.2 i h]
  · simp [hx.1 i h,hy.1 i h]

private def extend (S : Finset ι) (x : S→ℝ) : Vec ι := fun i => if h : i∈S then x ⟨i,h⟩ else 0

private theorem mul_extend (H : Mat ι) (S : Finset ι) (x : S→ℝ) (i : ι) :
    mulVec H (extend S x) i=∑ j : S,H i j*x j := by
  unfold mulVec
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ ns => by simp [extend,ns]),← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl (fun j _ => by simp [extend,j.property])

private theorem response_exists (H : Mat ι) (pd : Positive H) (w : Vec ι) (S : Finset ι) :
    ∃ r : Vec ι,response H w S r := by
  let W : (S→ℝ) →ₗ[ℝ] (S→ℝ) :=
    { toFun := fun x j => ∑ i : S,H j i*x i
      map_add' := by intro x y; funext j; simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by intro s x; funext j; simp [Pi.smul_apply,smul_eq_mul,mul_left_comm,Finset.mul_sum] }
  have injective : Function.Injective W := by
    intro x y e
    have V : W (x-y)=0 := by rw [_root_.map_sub,e,sub_self]
    let z := extend S (x-y)
    have zero : dot z (mulVec H z)=0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i∈S
      · have hi' := congrFun V ⟨i,hi⟩
        change (∑ j : S,H i j*(x-y) j)=0 at hi'
        rw [mul_extend H S (x-y),hi',mul_zero]
      · simp [z,extend,hi]
    have Z := energy_zero H pd zero
    funext j
    have G := congrFun Z j.val
    exact sub_eq_zero.mp (by simpa [z,extend,j.property] using G)
  obtain ⟨r,hr⟩ := LinearMap.surjective_of_injective (f:=W) injective (fun j => w j)
  refine ⟨extend S r,fun i hi => dif_neg hi,?_⟩
  intro i hi
  rw [mul_extend]
  exact congrFun hr ⟨i,hi⟩

private def addDiagonal (H : Mat ι) (d : Vec ι) : Mat ι := fun i j => H i j+if j=i then d i else 0

private theorem mul_diagonal (H : Mat ι) (d x : Vec ι) (i : ι) :
    mulVec (addDiagonal H d) x i=mulVec H x i+d i*x i := by
  simp only [mulVec,addDiagonal,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem pd_diagonal (H : Mat ι) (pd : Positive H) (d : Vec ι) (dn : ∀ i,0≤d i) :
    Positive (addDiagonal H d) := by
  refine ⟨?_,?_⟩
  · intro i j
    by_cases h : i=j
    · simp [h]
    · simp [addDiagonal,h,Ne.symm h,pd.symmetric i j]
  · intro x nx
    have e : dot x (mulVec (addDiagonal H d) x)=dot x (mulVec H x)+∑ i,d i*(x i)^2 := by
      unfold dot
      simp only [mul_diagonal,mul_add,Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e]
    exact add_pos_of_pos_of_nonneg (pd.strict _ nx) (Finset.sum_nonneg (fun i _ => mul_nonneg (dn i) (sq_nonneg _)))

private def bump (a : ι) (T : ℝ) : Vec ι := fun i => if i=a then T else 0

private theorem bump_nonneg (a : ι) {T : ℝ} (h : 0≤T) : ∀ i,0≤bump a T i := by
  intro i
  by_cases e : i=a <;> simp [bump,e,h]

private theorem response_bump (H : Mat ι) (pd : Positive H) (w : Vec ι) (P : Vec ι→Prop)
    (seg : ∀ x y : Vec ι, P x → P y → ∀ a : ℝ,0≤a → a≤1 → P (a • x+(1-a) • y))
    (original : ∀ S r,response H w S r → P r) (a : ι) {T : ℝ} (nt : 0≤T) :
    ∀ S r,response (addDiagonal H (bump a T)) w S r → P r := by
  intro S q hq
  by_cases ha : a∈S
  · obtain ⟨r,hr⟩ := response_exists H pd w S
    obtain ⟨u,hu⟩ := response_exists H pd w (S.erase a)
    have ua : u a=0 := hu.1 _ (by simp)
    by_cases rz : r a=0
    · have R : response (addDiagonal H (bump a T)) w S r := by
        refine ⟨hr.1,fun i hi => ?_⟩
        rw [mul_diagonal,hr.2 i hi]
        by_cases h : i=a <;> simp [bump,h,rz]
      have e := response_unique (pd_diagonal H pd _ (bump_nonneg a nt)) hq R
      rw [e]
      exact original _ _ hr
    · let v := r-u
      let g := w a-mulVec H u a
      have vN : v≠0 := by
        intro eq
        have G := congrFun eq a
        exact rz (by simpa [v,ua] using G)
      have ev : dot v (mulVec H v)=r a*g := by
        unfold dot
        rw [Finset.sum_eq_single a]
        · simp [v,g,map_sub,ua,hr.2 a ha]
        · intro i _ ne
          by_cases hi : i∈S
          · simp [v,map_sub,hr.2 i hi,hu.2 i (Finset.mem_erase.mpr ⟨ne,hi⟩)]
          · simp [v,hr.1 i hi,hu.1 i (fun h => hi (Finset.mem_of_mem_erase h))]
        · simp
      have pos : 0<r a*g := ev ▸ pd.strict v vN
      let b := g+T*r a
      have sameSign : 0<g*b := by
        have gp : 0<g^2 := sq_pos_of_ne_zero (by intro z; simp [z] at pos)
        dsimp [b]
        nlinarith [mul_nonneg nt pos.le]
      have bN : b≠0 := by intro e; simp [e] at sameSign
      let θ := g/b
      have θpos : 0<θ := by
        dsimp [θ]
        rcases lt_or_gt_of_ne bN with hn | hp
        · exact div_pos_of_neg_of_neg (neg_of_mul_pos_left sameSign hn.le) hn
        · exact div_pos (pos_of_mul_pos_left sameSign hp.le) hp
      have θeq : (1-θ)*g=θ*T*r a := by dsimp [θ]; field_simp [bN]; dsimp [b]; ring
      have θle : θ≤1 := by
        have P₀ : 0≤(1-θ)*g*g := by
          rw [θeq]
          calc
            θ*T*r a*g=θ*T*(r a*g) := by ring
            _ ≥ 0 := mul_nonneg (mul_nonneg θpos.le nt) pos.le
        by_contra! hh
        have gp : 0<g^2 := sq_pos_of_ne_zero (by intro z; simp [z] at pos)
        have neg := mul_neg_of_neg_of_pos (show 1-θ<0 by linarith) gp
        nlinarith
      let p := θ • r+(1-θ) • u
      have R : response (addDiagonal H (bump a T)) w S p := by
        refine ⟨?_,?_⟩
        · intro i hi
          simp [p,hr.1 i hi,hu.1 i (fun h => hi (Finset.mem_of_mem_erase h))]
        · intro i hi
          rw [mul_diagonal]
          by_cases eq : i=a
          · subst i
            simp only [p,map_add,map_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ua,mul_zero,add_zero,
              hr.2 a ha,bump,if_true]
            have G : mulVec H u a=w a-g := by dsimp [g]; ring
            rw [G]
            nlinarith only [θeq]
          · simp [p,map_add,map_scale,smul_eq_mul,hr.2 i hi,hu.2 i (Finset.mem_erase.mpr ⟨eq,hi⟩),bump,eq]
            ring
      rw [response_unique (pd_diagonal H pd _ (bump_nonneg a nt)) hq R]
      exact seg r u (original _ _ hr) (original _ _ hu) θ θpos.le θle
  · apply original S q
    refine ⟨hq.1,?_⟩
    intro i hi
    have v := hq.2 i hi
    rw [mul_diagonal] at v
    simpa [bump,show i≠a from fun e => ha (e ▸ hi)] using v

private theorem response_diag_closed (H : Mat ι) (pd : Positive H) (w : Vec ι) (P : Vec ι→Prop)
    (seg : ∀ x y : Vec ι, P x → P y → ∀ a : ℝ,0≤a → a≤1 → P (a • x+(1-a) • y))
    (original : ∀ S r,response H w S r → P r) (d : Vec ι) (dn : ∀ i,0≤d i) :
    ∀ S r,response (addDiagonal H d) w S r → P r := by
  let restrict (F : Finset ι) (i : ι) := if i∈F then d i else 0
  have Q (F : Finset ι) : ∀ S r,response (addDiagonal H (restrict F)) w S r → P r := by
    induction F using Finset.induction_on with
    | empty =>
      have E : addDiagonal H (restrict ∅)=H := by
        funext i j
        by_cases h : j=i <;> simp [addDiagonal,restrict,h]
      rw [E]
      exact original
    | @insert a F ha ih =>
      have E : addDiagonal H (restrict (insert a F))=addDiagonal (addDiagonal H (restrict F)) (bump a (d a)) := by
        funext i j
        by_cases h : i=a
        · subst i; simp [addDiagonal,restrict,bump,ha]
        · by_cases J : j=i <;> simp [addDiagonal,restrict,bump,h,J]
      rw [E]
      exact response_bump _ (pd_diagonal H pd _ (by intro i; by_cases h : i∈F <;> simp [restrict,h,dn]))
        w P seg ih a (dn a)
  have eq : restrict Finset.univ=d := by funext i; simp [restrict]
  simpa only [eq] using Q Finset.univ

private theorem dot_bump (a : ι) (t : ℝ) (v : Vec ι) : dot (bump a t) v=t*v a := by
  simp [dot,bump,ite_mul]

private theorem room_for_direction (lo hi x d : Vec ι) (box : inside lo hi x)
    (room : ∀ i, (0<d i → x i<hi i) ∧ (d i<0 → lo i<x i)) :
    ∃ ε : ℝ,0<ε ∧ ∀ t : ℝ,0<t → t≤ε → inside lo hi (x+t • d) := by
  classical
  let gap (i : ι) := if 0<d i then hi i-x i else if d i<0 then x i-lo i else 1
  let cap (i : ι) := gap i/(|d i|+1)
  let bounds := insert (1:ℝ) (Finset.univ.image cap)
  have NE : bounds.Nonempty := ⟨1,by simp [bounds]⟩
  have gp (i : ι) : 0<gap i := by
    dsimp [gap]
    split
    · rename_i q
      exact sub_pos.mpr ((room i).1 q)
    · split
      · rename_i q
        exact sub_pos.mpr ((room i).2 q)
      · exact zero_lt_one
  let ε := bounds.min' NE
  have ep : 0<ε := by
    have E : ε∈bounds := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp E with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨i,_,h⟩ := Finset.mem_image.mp h
      rw [← h]
      exact div_pos (gp i) (by positivity)
  refine ⟨ε,ep,?_⟩
  intro t tp te i
  have hc : t≤cap i := te.trans (Finset.min'_le _ _ (by simp [bounds]))
  have hd : t*|d i|≤gap i := by
    have G := (le_div_iff₀ (show 0 < |d i|+1 by positivity)).mp hc
    linarith
  change lo i≤x i+t*d i ∧ x i+t*d i≤hi i
  rcases lt_trichotomy (d i) 0 with dn | dz | dp
  · simp [gap,show ¬0<d i by linarith,dn,abs_of_neg dn] at hd
    have := mul_nonpos_of_nonneg_of_nonpos tp.le dn.le
    exact ⟨by linarith,by linarith [(box i).2]⟩
  · simpa [dz] using box i
  · simp [gap,dp,abs_of_pos dp] at hd
    have := mul_nonneg tp.le dp.le
    exact ⟨by linarith [(box i).1],by linarith⟩

private theorem slope_nonneg {H : Mat ι} (pd : Positive H) {w c lo hi x : Vec ι}
    (hx : minimizes H w c lo hi x) (d : Vec ι) (mass : dot w d=0)
    (room : ∀ i,(0<d i → x i<hi i) ∧ (d i<0 → lo i<x i)) :
    0≤dot d (mulVec H x+c) := by
  by_contra! n
  obtain ⟨ε,ep,feasible⟩ := room_for_direction lo hi x d hx.1 room
  let g := dot d (mulVec H x+c)
  let q := dot d (mulVec H d)
  have qp : 0≤q := energy_nonneg H pd d
  have q1 : 0<q+1 := by linarith
  let t := min ε (-g/(q+1))
  have tp : 0<t := lt_min ep (div_pos (neg_pos.mpr n) q1)
  have e1 : t≤ε := min_le_left _ _
  have e2 : t≤ -g/(q+1) := min_le_right _ _
  have b : t*q≤ -g := by
    have G := (le_div_iff₀ q1).mp e2
    linarith
  have E : dot w (x+t • d)=dot w x := by
    rw [dot_swap w,dot_add,dot_scale,dot_swap d,mass,mul_zero,add_zero,dot_swap x]
  have o := hx.2 _ (feasible t tp e1) E
  have dlt : t*(g+t*q/2)<0 := mul_neg_of_pos_of_neg tp (by dsimp [g]; linarith)
  have X := objective_delta H pd c x d t
  change objective H c (x+t • d)-objective H c x=t*g+t^2*q/2 at X
  nlinarith only [o,X,dlt]

private def gradient (H : Mat ι) (w c : Vec ι) (x : Vec ι) (t : ℝ) : Vec ι :=
  mulVec H x+c-t • w

private def signs (lo hi x g : Vec ι) : Prop :=
  ∀ i,(lo i<x i → g i≤0) ∧ (x i<hi i → 0≤g i)

private theorem multipliers {H : Mat ι} (pd : Positive H) {w c lo hi x : Vec ι} (wp : ∀ i,0<w i)
    (hx : minimizes H w c lo hi x) : ∃ t : ℝ,signs lo hi x (gradient H w c x t) := by
  classical
  let ratio (i : ι) := (mulVec H x+c) i / w i
  have pair (i j : ι) (inc : x i<hi i) (dec : lo j<x j) : ratio j≤ratio i := by
    by_cases ij : i=j
    · subst j; rfl
    let d := bump i (1/w i)+bump j (-(1/w j))
    have mp : dot w d=0 := by
      rw [dot_swap w,dot_add,dot_bump,dot_bump]
      field_simp [(wp i).ne',(wp j).ne']
      <;> ring
    have dr (k : ι) : (0<d k → x k<hi k) ∧ (d k<0 → lo k<x k) := by
      by_cases ki : k=i
      · subst k
        have e : d i=1/w i := by simp [d,bump,ij]
        rw [e]
        have D := one_div_pos.mpr (wp i)
        exact ⟨fun _ => inc,fun q => (lt_asymm D q).elim⟩
      · by_cases kj : k=j
        · subst k
          have e : d j= -(1/w j) := by simp [d,bump,ki]
          rw [e]
          have D := neg_lt_zero.mpr (one_div_pos.mpr (wp j))
          exact ⟨fun q => (lt_asymm D q).elim,fun _ => dec⟩
        · simp [d,bump,ki,kj]
    have slope := slope_nonneg pd hx d mp dr
    rw [dot_add,dot_bump,dot_bump] at slope
    apply sub_nonneg.mp
    simpa only [ratio,div_eq_inv_mul,one_div,mul_one,neg_mul,sub_eq_add_neg] using slope
  suffices h : ∃ t : ℝ,(∀ i,lo i<x i → ratio i≤t) ∧ (∀ i,x i<hi i → t≤ratio i) by
    obtain ⟨t,hd,hi'⟩ := h
    refine ⟨t,fun i => ⟨fun I => ?_,fun I => ?_⟩⟩
    · have G := (div_le_iff₀ (wp i)).mp (hd i I)
      change (mulVec H x+c) i-t*w i≤0
      linarith
    · have G := (le_div_iff₀ (wp i)).mp (hi' i I)
      change 0≤(mulVec H x+c) i-t*w i
      linarith
  let L := Finset.univ.filter (fun i => lo i<x i)
  let R := Finset.univ.filter (fun i => x i<hi i)
  by_cases l : L.Nonempty
  · obtain ⟨j,hj,mx⟩ := Finset.exists_max_image L ratio l
    refine ⟨ratio j,fun i h => mx i (by simp [L,h]),fun i h => pair i j h ?_⟩
    simpa [L] using hj
  · have L0 (i : ι) (h : lo i<x i) : False := l ⟨i,by simp [L,h]⟩
    by_cases r : R.Nonempty
    · obtain ⟨i,_,mn⟩ := Finset.exists_min_image R ratio r
      exact ⟨ratio i,fun j h => (L0 j h).elim,fun j h => mn j (by simp [R,h])⟩
    · exact ⟨0,fun j h => (L0 j h).elim,fun j h => (r ⟨j,by simp [R,h]⟩).elim⟩

private theorem signs_suffice {H : Mat ι} (pd : Positive H) {w c lo hi x : Vec ι} {t : ℝ}
    (hx : inside lo hi x) (K : signs lo hi x (gradient H w c x t)) : minimizes H w c lo hi x := by
  refine ⟨hx,?_⟩
  intro y hy mass
  let d := y-x
  have e : x+(1:ℝ) • d=y := by dsimp [d]; simp [add_comm x]
  have g : dot d (gradient H w c x t) = dot d (mulVec H x+c) := by
    have Z : dot w d=0 := by
      change dot w (y-x)=0
      rw [dot_swap w,dot_sub,dot_swap y,dot_swap x,mass,sub_self]
    unfold gradient
    rw [dot_swap d,dot_sub,dot_scale,Z,mul_zero,sub_zero,dot_swap]
  have G : 0≤dot d (gradient H w c x t) := by
    unfold dot
    apply Finset.sum_nonneg
    intro i _
    rcases lt_trichotomy (x i) (y i) with hp | he | hn
    · exact mul_nonneg (sub_nonneg.mpr hp.le) ((K i).2 (hp.trans_le (hy i).2))
    · simp [d,he]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn.le) ((K i).1 ((hy i).1.trans_lt hn))
  have O := objective_delta H pd c x d 1
  rw [e] at O
  rw [g] at G
  linarith [energy_nonneg H pd d]

private theorem secant_closed (H : Mat ι) (pd : Positive H) (w : Vec ι) (wp : ∀ i,0<w i)
    (P : Vec ι→Prop) (z : P 0) (scale : ∀ a : ℝ,0≤a → ∀ r : Vec ι,P r → P (a • r))
    (seg : ∀ x y : Vec ι, P x → P y → ∀ a : ℝ,0≤a → a≤1 → P (a • x+(1-a) • y))
    (original : ∀ S r,response H w S r → P r) {c lo hi x y : Vec ι}
    (hx : minimizes H w c lo hi x) (hy : minimizes H w c lo hi y)
    (m : dot w x≤dot w y) : P (y-x) := by
  classical
  by_cases xy : x=y
  · simpa [xy] using z
  obtain ⟨μ,Kx⟩ := multipliers pd wp hx
  obtain ⟨ν,Ky⟩ := multipliers pd wp hy
  let d := y-x
  let S := Finset.univ.filter fun i => x i≠y i
  let gx := gradient H w c x μ
  let gy := gradient H w c y ν
  let T (i : ι) := (gx i-gy i)/d i
  have ds (i : ι) (h : i∉S) : d i=0 := by
    have e : x i=y i := by simpa [S] using h
    simp [d,e]
  have tn (i : ι) : 0≤T i := by
    rcases lt_trichotomy (x i) (y i) with hp | he | hn
    · have G : gy i≤0 := (Ky i).1 ((hx.1 i).1.trans_lt hp)
      have F : 0≤gx i := (Kx i).2 (hp.trans_le (hy.1 i).2)
      exact div_nonneg (sub_nonneg.mpr (G.trans F)) (sub_nonneg.mpr hp.le)
    · simp [T,d,he]
    · have F : gx i≤0 := (Kx i).1 ((hy.1 i).1.trans_lt hn)
      have G : 0≤gy i := (Ky i).2 (hn.trans_le (hx.1 i).2)
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (F.trans G)) (sub_nonpos.mpr hn.le)
  have eq (i : ι) (hi' : i∈S) : mulVec (addDiagonal H T) d i=(ν-μ)*w i := by
    have ne : d i≠0 := by
      have e : x i≠y i := by simpa [S] using hi'
      exact sub_ne_zero.mpr (Ne.symm e)
    rw [mul_diagonal]
    have TX : T i*d i=gx i-gy i := by change (gx i-gy i)/d i*d i=_; exact div_mul_cancel₀ _ ne
    rw [TX]
    simp only [d,gx,gy,gradient,map_sub,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have D : dot d (mulVec (addDiagonal H T) d)=(ν-μ)*dot w d := by
    rw [dot_swap w]
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ii : i∈S
    · rw [eq i ii]; ring
    · simp [ds i ii]
  have ne : d≠0 := sub_ne_zero.mpr (Ne.symm xy)
  have pd' := pd_diagonal H pd T tn
  have mass : 0≤dot w d := by
    change 0≤dot w (y-x)
    rw [dot_swap w,dot_sub,dot_swap y,dot_swap x]
    exact sub_nonneg.mpr m
  have s : 0<ν-μ := pos_of_mul_pos_left (D ▸ pd'.strict d ne) mass
  let r := (ν-μ)⁻¹ • d
  have rr : response (addDiagonal H T) w S r := by
    refine ⟨fun i h => by simp [r,ds i h],fun i h => ?_⟩
    simp only [r,map_scale,Pi.smul_apply,smul_eq_mul,eq i h,← mul_assoc,inv_mul_cancel₀ s.ne',one_mul]
  have p := scale (ν-μ) s.le r (response_diag_closed H pd w P seg original T tn S r rr)
  simpa [r,smul_smul,mul_inv_cancel₀ s.ne'] using p

private theorem criterion {H : Mat ι} {w : Vec ι} (pd : Positive H) (wp : ∀ i,0<w i) :
    monotoneBoxes H w ↔ nonnegativeBlocks H w := by
  constructor
  · intro all S r R i
    by_cases e : r=0
    · simp [e]
    let lo (i : ι) := if i∈S then -1-|r i| else 0
    let hi (i : ι) := 1+|r i|
    let c (i : ι) := if i∈S then 0 else 1+|mulVec H r i-w i|
    have ins0 : inside lo hi 0 := by
      intro j
      change lo j≤0 ∧ 0≤hi j
      have A := abs_nonneg (r j)
      refine ⟨?_,by dsimp [hi]; linarith⟩
      by_cases jS : j∈S
      · simp only [lo,jS,if_true]; linarith
      · simp [lo,jS]
    have insr : inside lo hi r := by
      intro j
      by_cases jS : j∈S
      · simp [lo,hi,jS]
        constructor <;> linarith [neg_abs_le (r j),le_abs_self (r j)]
      · simp [lo,hi,jS,R.1 j jS]
    have k0 : signs lo hi 0 (gradient H w c 0 0) := by
      intro j
      simp only [gradient,map_zero,zero_add,zero_smul,sub_zero,Pi.zero_apply]
      by_cases jS : j∈S
      · simp [c,jS]
      · simp [lo,c,jS]
        intro _
        positivity
    have kr : signs lo hi r (gradient H w c r 1) := by
      intro j
      simp only [gradient,one_smul,Pi.sub_apply,Pi.add_apply]
      by_cases jS : j∈S
      · simp [c,jS,R.2 j jS]
      · simp [c,lo,jS,R.1 j jS]
        intro _
        linarith only [neg_abs_le (mulVec H r j-w j)]
    have eq : dot r (mulVec H r)=dot w r := by
      rw [dot_swap w]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases jS : j∈S <;> simp [R.1,R.2,jS]
    have mm : dot w (0 : Vec ι)≤dot w r := by rw [dot_swap w,dot_zero,← eq]; exact (pd.strict r e).le
    exact all c lo hi 0 r (signs_suffice pd ins0 k0) (signs_suffice pd insr kr) mm i
  · intro B c lo hi x y hx hy mass i
    let P (r : Vec ι) := ∀ j,0≤r j
    have z : P 0 := by intro j; rfl
    have scale (a : ℝ) (an : 0≤a) (r : Vec ι) (hr : P r) : P (a • r) :=
      fun j => mul_nonneg an (hr j)
    have seg (p q : Vec ι) (hp : P p) (hq : P q) (a : ℝ) (an : 0≤a) (a1 : a≤1) :
        P (a • p+(1-a) • q) :=
      fun j => add_nonneg (mul_nonneg an (hp j)) (mul_nonneg (sub_nonneg.mpr a1) (hq j))
    exact sub_nonneg.mp (secant_closed H pd w wp P z scale seg B hx hy mass i)

end QuadraticBox

open QuadraticBox

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (H : Mat ι) (w : Vec ι)
    (pd : Positive H) (wp : ∀ i,0<w i) : monotoneBoxes H w ↔ nonnegativeBlocks H w := by
  exact criterion pd wp
