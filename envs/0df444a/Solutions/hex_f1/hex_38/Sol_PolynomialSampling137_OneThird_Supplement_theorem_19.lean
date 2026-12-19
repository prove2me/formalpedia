-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T09:41:21.201738+00:00
-- url     : https://prove2.me/submissions/2a088a62-c680-4ef2-83ff-7d266d666588

import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
import Definitions.hex_14.hex_a2.Def_PolynomialSampling137_OneThird_Supplement_FlatSources

noncomputable section
open PolynomialSampling137.OneThird Finset
namespace Amplify89
open Real
open scoped ENNReal
abbrev B := ZMod 2
lemma bits (x : B) : x = 0 ∨ x = 1 := by revert x; decide
variable {s n t : ℕ} {p : ℝ}
variable {A D : Type} [Fintype A] [Fintype D]
lemma swap (g : A → D → ℝ) :
    uniformAverage (fun a => uniformAverage (g a)) =
      uniformAverage (fun d => uniformAverage (fun a => g a d)) := by
  unfold uniformAverage
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]
lemma avmono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)
lemma avconst [Nonempty A] (r : ℝ) : uniformAverage (fun _ : A => r) = r := by
  simp [uniformAverage,mul_div_cancel_left₀, Fintype.card_ne_zero]
lemma avsum (g : A → D → ℝ) :
    uniformAverage (fun x => ∑ i, g x i) = ∑ i, uniformAverage (fun x => g x i) := by
  unfold uniformAverage
  rw [sum_comm,sum_div]
lemma avmul (g : A → ℝ) (k : ℝ) : uniformAverage (fun x => k * g x) = k * uniformAverage g := by
  unfold uniformAverage
  rw [← mul_sum,mul_div_assoc]
lemma avpair (g : A × D → ℝ) :
    uniformAverage g = uniformAverage (fun x => uniformAverage (fun y => g (x,y))) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring
lemma uniform [AddCommGroup A] [AddCommGroup D] (L : A → D)
    (hL : ∀ a b, L (a+b) = L a + L b) (hs : Function.Surjective L) (g : D → ℝ) :
    uniformAverage (fun a => g (L a)) = uniformAverage g := by
  have h (d : D) : uniformAverage (fun a => g (L a + d)) = uniformAverage (fun a => g (L a)) := by
    obtain ⟨c,rfl⟩ := hs d
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun a => by simp [hL])
  have e (a : A) : uniformAverage (fun d => g (L a + d)) = uniformAverage g := by
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (L a)) _ _ (fun _ => rfl)
  have H := swap (fun d a => g (L a + d))
  simpa only [h,e,avconst] using H

abbrev Params (s t : ℕ) := Word s × (Fin t → Word s)
def V (v : Word t) (a : Params s t) := cubeVertex a.1 a.2 v
lemma linearV (v : Word t) (a b : Params s t) : V v (a+b) = V v a + V v b := by
  funext i
  simp [V,cubeVertex,mul_add,sum_add_distrib]
  abel
def W (f : Word s → ℝ) (a : Params s t) := ∏ v, f (V v a)
lemma squareAv [Nonempty A] (g : A → ℝ) :
    (uniformAverage g)^2 ≤ uniformAverage (fun a => g a ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold uniformAverage
  field_simp
  nlinarith

def splitDir (X : Type) (u : ℕ) : X × (Fin u → X) ≃ (Fin (u+1) → X) :=
  Fin.consEquiv (fun _ => X)

lemma prodSplit (f : Word s → ℝ) (x y : Word s) (h : Fin t → Word s) :
    W f (x,splitDir _ t (y,h)) = W f (x,h) * W f (x+y,h) := by
  let G := fun v : Word (t+1) => f (cubeVertex x (splitDir _ t (y,h)) v)
  have he (b : B) (v : Word t) :
      G (splitDir B t (b,v)) = f (cubeVertex (x + b • y) h v) := by
    unfold G
    congr 1
    funext i
    change x i + ∑ j, (Fin.cons b v : Word (t+1)) j * (Fin.cons y h : Fin (t+1) → Word s) j i = _
    rw [Fin.sum_univ_succ]
    simp [cubeVertex,add_assoc]
  change (∏ v, G v) = _
  rw [← Equiv.prod_comp (splitDir B t) G, Fintype.prod_prod_type,
    show (univ : Finset B) = {0,1} by decide]
  simp [he,W,V]

lemma avDir (g : (Fin (t+1) → Word s) → ℝ) :
    uniformAverage g = uniformAverage (fun h : Fin t → Word s =>
      uniformAverage (fun y : Word s => g (splitDir _ t (y,h)))) := by
  have e : uniformAverage g = uniformAverage (fun z => g (splitDir _ t z)) := by
    unfold uniformAverage
    rw [Equiv.sum_comp,Fintype.card_congr (splitDir (Word s) t)]
  rw [e,avpair,swap]

lemma recur (f : Word s → ℝ) (t : ℕ) :
    (cubeAverage t f)^2 ≤ cubeAverage (t+1) f := by
  have e (h : Fin t → Word s) (x : Word s) :
      uniformAverage (fun y => W f (x,h) * W f (x+y,h)) =
        uniformAverage (fun y => W f (y,h)) * W f (x,h) := by
    rw [avmul,mul_comm]
    congr 1
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  change (uniformAverage (fun x : Word s => uniformAverage (fun h : Fin t → Word s => W f (x,h))))^2 ≤
    uniformAverage (fun x : Word s => uniformAverage (fun h : Fin (t+1) → Word s => W f (x,h)))
  simp_rw [avDir (t:=t) (s:=s),prodSplit,e]
  rw [swap, swap (fun x h => uniformAverage (fun y => W f (y,h)) * W f (x,h))]
  simp_rw [avmul,← sq]
  exact squareAv _

lemma cubeLower (t : ℕ) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (uniformAverage f) ^ (2 ^ t) ≤ cubeAverage t f := by
  induction t with
  | zero =>
    have h (x : Word s) (d : Fin 0 → Word s) (v : Word 0) : cubeVertex x d v = x := by
      funext i; simp [cubeVertex]
    simp [cubeAverage,h,Word,avconst]
  | succ t ih =>
    rw [pow_succ,pow_mul]
    have hn : 0 ≤ uniformAverage f :=
      div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
    exact (pow_le_pow_left₀ (pow_nonneg hn _) ih 2).trans (recur f t)
lemma sumBits (f : B → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [show (univ : Finset B) = {0,1} by decide]
  simp

def coin (p : ℝ) (b : B) := if b = 1 then p else 1-p
lemma singleV (v : Word t) (g : Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a)) = uniformAverage g := by
  apply uniform _ (linearV v)
  intro x
  exact ⟨(x,0),by funext k; simp [V,cubeVertex]⟩

lemma doubleV (v w : Word t) (h : v ≠ w) (g : Word s → Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a) (V w a)) =
      uniformAverage (fun x => uniformAverage (g x)) := by
  let L := fun a : Params s t => (V v a,V w a)
  have hs : Function.Surjective L := by
    rintro ⟨x,y⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    let dir := fun i : Fin t => if i = j then y-x else (0:Word s)
    have e (b : Word s) (u : Word t) (k : Fin s) :
        V u (b,dir) k = b k + u j * (y k - x k) := by
      unfold V cubeVertex
      rw [sum_eq_single j]
      · simp [dir]
      · intro i _ hi; simp [dir,hi]
      · simp
    have neg (a b : B) : a + (b-a) = b := by abel
    have neg' (a b : B) : b + (b-a) = a := by
      revert a b; decide
    rcases bits (v j) with hv|hv <;> rcases bits (w j) with hw|hw
    · exact (hj (hv.trans hw.symm)).elim
    · exact ⟨(x,dir),Prod.ext (by funext k; simp [L,e,hv]) (by funext k; simp [L,e,hw,neg])⟩
    · exact ⟨(y,dir),Prod.ext (by funext k; simp [L,e,hv,neg']) (by funext k; simp [L,e,hw])⟩
    · exact (hj (hv.trans hw.symm)).elim
  exact (uniform L (fun a b => Prod.ext (linearV _ _ _) (linearV _ _ _)) hs
    (fun z => g z.1 z.2)).trans (avpair _)

lemma bernPos (hp : 0 < p) (hq : p < 1) (y : Word n) :
    0 ≤ bernoulliProductMass p n y := prod_nonneg fun i _ => by split <;> linarith

lemma clip (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) :
    ∃ f : Word s → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      uniformAverage f = overlap (samplerMass Q) (bernoulliProductMass p n) ∧
      ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y := by
  classical
  let M := bernoulliProductMass p n
  let P := samplerMass Q
  let w := fun y => min (P y) (M y) / P y
  have pos (y) : 0 ≤ P y := by unfold P samplerMass uniformAverage; positivity
  have hw (y) : 0 ≤ w y ∧ w y ≤ 1 := by
    have hm : 0 ≤ M y := bernPos hp hq _
    refine ⟨div_nonneg (le_min (pos y) hm) (pos y),?_⟩
    rcases (pos y).eq_or_lt with h|h
    · simp [w,← h]
    exact (div_le_one h).mpr (min_le_left _ _)
  have ev (g : Word n → ℝ) : uniformAverage (fun x => w (Q x) * g (Q x)) =
      ∑ y, min (P y) (M y) * g y := by
    have e (y) : min (P y) (M y) * g y = P y * (w y * g y) := by
      rw [← mul_assoc]
      rcases (pos y).eq_or_lt with h|h
      · rw [← h,min_eq_left (show 0 ≤ M y from bernPos hp hq _),zero_mul, zero_mul, zero_mul]
      · rw [show P y * w y = _ from mul_div_cancel₀ _ h.ne']
    simp_rw [e]
    unfold P samplerMass uniformAverage
    simp_rw [div_mul_eq_mul_div,sum_mul]
    rw [← sum_div,sum_comm]
    simp
  refine ⟨fun x => w (Q x), fun x => hw _,?_,fun g hg => (ev g).trans_le ?_⟩
  · simpa only [mul_one,overlap,P,M] using ev (fun _ => 1)
  · exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (hg y)

lemma exponential [Nonempty A] (g : A → ℝ) (b : ℝ) (h : b ≤ uniformAverage g) :
    exp b ≤ uniformAverage (fun i => exp (g i)) := by
  have hl := avmono (f:=fun i => g i - b + 1) (g:=fun i => exp (g i) / exp b)
    (fun i => by rw [← Real.exp_sub]; exact Real.add_one_le_exp _)
  have hv : uniformAverage (fun i => g i - b + 1) = uniformAverage g - b + 1 := by
    unfold uniformAverage
    rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    field_simp
  have he : uniformAverage (fun i => exp (g i) / exp b) =
      uniformAverage (fun i => exp (g i)) / exp b := by
    unfold uniformAverage
    rw [← sum_div,div_right_comm]
  rw [hv,he,le_div_iff₀ (exp_pos _)] at hl
  exact (le_mul_of_one_le_left (exp_pos b).le (by linarith : 1 ≤ uniformAverage g - b + 1)).trans hl

end Amplify89
open PolynomialSampling137.OneThird Finset
namespace Restrict91
open MvPolynomial
abbrev F := ZMod 2
variable {s n t d r : ℕ}

lemma reduce (P : MvPolynomial (Fin t) F) (hP : P.totalDegree ≤ d) :
    DegreeLE d (fun x => eval x P) := by
  classical
  let cut := fun m : Fin t →₀ ℕ => Finsupp.mapRange (fun e => min e 1) (by simp) m
  let G := fun m => monomial (cut m) (coeff m P)
  refine ⟨∑ m ∈ P.support, G m, ?_, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    unfold G
    rw [totalDegree_monomial _ (mem_support_iff.mp hm)]
    have h : cut m ≤ m := fun i => by simp [cut]
    exact (Finsupp.degree_mono h).trans ((Finset.le_sup (f:=fun m : Fin t →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
  · intro m hm i
    obtain ⟨l,hl,he⟩ := mem_biUnion.mp (support_sum hm)
    simp only [G,support_monomial,if_neg (mem_support_iff.mp hl),mem_singleton] at he
    simp [he,cut]
  · intro x
    dsimp only
    conv_rhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    apply sum_congr rfl
    intro m _
    unfold G
    rw [eval_monomial,eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (subset_univ _) _ (by simp),
      Finsupp.prod_of_support_subset m (subset_univ _) _ (by simp)]
    apply prod_congr rfl
    intro i _
    rcases Amplify89.bits (x i) with h|h
    · by_cases he : m i = 0
      · simp [cut,h,he]
      · simp [cut,h,zero_pow he,min_eq_right (show 1 ≤ m i by omega)]
    · simp [h]

lemma restrictDegree (f : Word s → F) (hf : DegreeLE d f)
    (x : Word s) (h : Fin t → Word s) : DegreeLE d (fun v => f (cubeVertex x h v)) := by
  classical
  obtain ⟨P,hP,_,he⟩ := hf
  let L := fun i : Fin s => C (x i) + ∑ j : Fin t, X j * C (h j i)
  have hL (i) : (L i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le ?_)
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  let G := fun m : Fin s →₀ ℕ => C (coeff m P) * ∏ i ∈ m.support, L i ^ m i
  have hd : (∑ m ∈ P.support, G m).totalDegree ≤ d := by
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply le_trans _ ((Finset.le_sup (f:=fun m : Fin s →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
    apply sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hL i))
  have e : (fun v => f (cubeVertex x h v)) = fun v => eval v (∑ m ∈ P.support, G m) := by
    funext v
    rw [← he]
    conv_lhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    apply sum_congr rfl
    intro m _
    simp [G,eval_monomial,Finsupp.prod,L,cubeVertex]
  rw [e]
  exact reduce _ hd

end Restrict91
open PolynomialSampling137.OneThird.Supplement Amplify89
namespace Occupancy92
variable {k d a s n : ℕ}
def ball (k d : ℕ) : Finset (Finset (Fin k)) :=
  (range (min k d + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin k)))

lemma memBall (u : Finset (Fin a)) (h : u.card ≤ d) : u ∈ ball a d := by
  refine mem_biUnion.mpr ⟨u.card, mem_range.mpr (Nat.lt_succ_of_le (le_min ?_ h)),
    mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  simpa using card_le_univ u

def features (d : ℕ) (v : Word a) : (ball a d) → B := fun U => ∏ i ∈ U.val, v i

open MvPolynomial in
lemma coord {ι : Type} [Fintype ι] (x : ι → Word a) (c : ι → B)
    (hc : ∑ i, c i • features d (x i) = 0)
    (g : Word a → B) (hg : DegreeLE d g) : ∑ i, c i * g (x i) = 0 := by
  obtain ⟨P,hP,hml,he⟩ := hg
  have he' (i) : g (x i) = ∑ m ∈ P.support, coeff m P * (∏ j ∈ m.support, x i j) := by
    rw [← he]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro m hm
    rw [eval_monomial]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hp := Finsupp.mem_support_iff.mp hj
    have hle := hml m hm j
    rw [show m j = 1 by omega]; exact pow_one _
  simp_rw [he',mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have hs : m.support.card ≤ d := by
    apply le_trans _ ((Finset.le_sup (f:=fun m : Fin a →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
    simpa [Finsupp.sum] using (sum_le_sum (s:=m.support) (f:=fun _ => 1) (g:=fun j => m j)
      (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)))
  have hh := congrFun hc ⟨m.support,memBall _ hs⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,features,Pi.zero_apply] at hh
  simp_rw [mul_left_comm (c _) (coeff m P),← mul_sum,hh,mul_zero]


lemma vanish : ∑ v : Word (d+1), (1:B) • features d v = 0 := by
  funext u
  obtain ⟨k,hk⟩ := mem_biUnion.mp u.property
  have hcard := (mem_powersetCard.mp hk.2).2
  have hk' := mem_range.mp hk.1
  have hp : ∃ i, i ∉ u.val := by
    by_contra! h
    have hfull := eq_univ_iff_forall.mpr h
    rw [hfull,card_univ,Fintype.card_fin] at hcard
    omega
  obtain ⟨j,hj⟩ := hp
  let w := fun (i : Fin (d+1)) (b : B) => if i ∈ u.val then b else 1
  have hw (v : Word (d+1)) : features d v u = ∏ i, w i (v i) := by
    simp [w,features]
  simp only [Finset.sum_apply,one_smul,hw,Pi.zero_apply]
  rw [← Fintype.prod_sum w]
  apply prod_eq_zero (mem_univ j)
  simp [w,hj,B,ZMod.card]; decide

lemma nonzero (q : Word (d+2) → B) (hq : DegreeLE d q) :
    let U := univ.filter fun v => q v = 1
    U.card = 0 ∨ 4 ≤ U.card := by
  classical
  intro U
  have hv (S : Finset (Fin (d+2))) (hS : S.card ≤ d+1) :
      ∑ v : Word (d+2), ∏ i ∈ S, v i = (0:B) := by
    have eh := congrFun (vanish (d:=d+1)) ⟨S,memBall _ hS⟩
    simpa [Finset.sum_apply,features] using eh
  have h0 : ∑ v : Word (d+2), (1:B) • features d v = 0 := by
    funext u
    obtain ⟨k,hk⟩ := mem_biUnion.mp u.property
    have hcard := (mem_powersetCard.mp hk.2).2
    have hlt := mem_range.mp hk.1
    simpa [Finset.sum_apply,features] using hv u.val (by omega)
  have h1 (j : Fin (d+2)) : ∑ v : Word (d+2), v j • features d v = 0 := by
    funext u
    obtain ⟨k,hk⟩ := mem_biUnion.mp u.property
    have hcard := (mem_powersetCard.mp hk.2).2
    have hlt := mem_range.mp hk.1
    have hc := card_insert_le j u.val
    have he (v : Word (d+2)) : v j * (∏ i ∈ u.val, v i) = ∏ i ∈ insert j u.val, v i := by
      by_cases hm : j ∈ u.val
      · rw [insert_eq_of_mem hm,← mul_prod_erase _ _ hm,← mul_assoc]
        have hx : ∀ b : B, b * b = b := by decide
        rw [hx]
      · rw [prod_insert hm]
    simp only [Finset.sum_apply,Pi.smul_apply,features,smul_eq_mul,he,Pi.zero_apply]
    exact hv _ (by omega)
  have ec (f : Word (d+2) → B) : ∑ v ∈ U, f v = ∑ v, f v * q v := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    rcases bits (q v) with e|e <;> simp [e]
  have even : Even U.card := by
    rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    simpa using (ec (fun _ => 1)).trans (coord (fun x => x) _ h0 q hq)
  by_cases h : U.card = 2
  · obtain ⟨v,w,hne,he⟩ := card_eq_two.mp h
    exfalso
    apply hne
    funext j
    have hsum := (ec (fun v => v j)).trans (coord (fun x => x) _ (h1 j) q hq)
    rw [he,sum_pair hne] at hsum
    exact (show ∀ b c : B, b+c = 0 → b=c by decide) _ _ hsum
  obtain ⟨k,hk⟩ := even
  omega

open Real
variable {t : ℕ} {p : ℝ}

lemma factor (hp : 0 < p) (hq : p < 1) (f : Fin n → B → ℝ) (h : Fin n → ℝ)
    (he : ∀ i, ∑ b, coin p b * exp (f i b) ≤ exp (h i)) :
    ∑ y : Word n, bernoulliProductMass p n y * exp (∑ i, f i (y i)) ≤ exp (∑ i, h i) := by
  let g := fun (i : Fin n) (b : B) => coin p b * exp (f i b)
  calc
    _ = ∏ i, ∑ b, g i b := by
      rw [Fintype.prod_sum g]
      apply sum_congr rfl
      intro y _
      simp only [bernoulliProductMass,Real.exp_sum,g,coin,prod_mul_distrib]
    _ ≤ ∏ i, exp (h i) := prod_le_prod
      (fun i _ => sum_nonneg fun b _ => mul_nonneg (by unfold coin; split <;> linarith) (exp_pos _).le)
      (fun i _ => he i)
    _ = _ := (Real.exp_sum _ _).symm

def pen (p : ℝ) (y : Word n) := ∑ i, -(3/64:ℝ)*p*bitReal (y i)
def cost (p : ℝ) (y z : Word n) := ∑ i, (bitReal (y i)*bitReal (z i)/8 - 3/16*p*bitReal (y i))

lemma firstExp (hp : 0 < p) (hq : p < 1) :
    ∑ y : Word n, bernoulliProductMass p n y * exp (pen p y) ≤ exp (n * (-p^2/64)) := by
  have e := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x:=-3/64*p) (by rw [abs_le]; constructor <;> linarith))).2
  have hh : exp (-3/64*p) ≤ 1 - p/64 := by nlinarith
  have hb : ∑ b, coin p b * exp (-(3/64:ℝ)*p*bitReal b) ≤ exp (-p^2/64) := by
    rw [sumBits]
    simp [coin,bitReal]
    rw [show -(3 / 64 * p) = -3/64*p by ring]
    nlinarith [Real.add_one_le_exp (-p^2/64),mul_le_mul_of_nonneg_left hh hp.le]
  simpa only [pen,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    factor hp hq (fun (_ : Fin n) b => -(3/64:ℝ)*p*bitReal b)
      (fun _ => -p^2/64) (fun _ => hb)

lemma secondExp (hp : 0 < p) (hq : p < 1) (y : Word n) :
    ∑ z : Word n, bernoulliProductMass p n z * exp (cost p y z) ≤ exp (pen p y) := by
  apply factor hp hq (fun i b => bitReal (y i)*bitReal b/8 - 3/16*p*bitReal (y i))
    (fun i => -(3/64:ℝ)*p*bitReal (y i))
  intro i
  rw [sumBits]
  rcases bits (y i) with e|e
  · simp [e,coin,bitReal]
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=1/8) (by norm_num))).2
  simp [e,coin,bitReal,Real.exp_sub,Real.exp_neg]
  field_simp
  rw [show p*3/16 = 9/64*p + p*3/64 by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hh hp.le,Real.add_one_le_exp (9/64*p)]

def score (p : ℝ) (v w : Word t) (y z : Word n) :=
  if v=w then ∑ i, -(3/16:ℝ)*p*bitReal (y i) else cost p y z

def S (Q : Word s → Word n) (p : ℝ) (a : Params s t) (z : Word t × Word t) :=
  score p z.1 z.2 (Q (V z.1 a)) (Q (V z.2 a))

lemma weighted (hp : 0 < p) (hq : p < 1) (Q : Word s → Word n) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hc : ∀ g : Word n → ℝ, (∀ y, 0 ≤ g y) →
        uniformAverage (fun x => f x * g (Q x)) ≤ ∑ y, bernoulliProductMass p n y * g y)
    (z : Word t × Word t) :
    uniformAverage (fun a : Params s t => W f a * exp (S Q p a z)) ≤ exp (n * (-p^2/64)) := by
  obtain ⟨v,w⟩ := z
  have sub (a : Params s t) (T : Finset (Word t)) :
      W f a ≤ ∏ i ∈ T, f (V i a) :=
    prod_le_prod_of_subset_of_le_one (subset_univ T) (fun i _ => (hf _).1) (fun i _ _ => (hf _).2)
  let G := fun y : Word n => exp (pen p y)
  have hG := (hc G (fun _ => (exp_pos _).le)).trans (firstExp hp hq)
  by_cases he : v = w
  · subst w
    refine le_trans ?_ hG
    rw [← singleV v (fun x => f x * G (Q x))]
    apply avmono
    intro a
    apply mul_le_mul (by simpa using sub a {v}) _ (exp_pos _).le (hf _).1
    unfold G
    rw [Real.exp_le_exp]
    simp only [S,score,if_true,pen]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right (by linarith)
    unfold bitReal
    split <;> norm_num
  let g := fun x y : Word s => f x * (f y * exp (cost p (Q x) (Q y)))
  calc
    _ ≤ uniformAverage (fun a : Params s t => g (V v a) (V w a)) := by
      apply avmono
      intro a
      simp only [S,score,if_neg he,g,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa [he] using sub a {v,w}) (exp_pos _).le
    _ = _ := doubleV v w he g
    _ ≤ _ := by
      refine le_trans ?_ hG
      apply avmono
      intro x
      unfold g
      rw [avmul]
      exact mul_le_mul_of_nonneg_left ((hc (fun y => exp (cost p (Q x) y))
        (fun _ => (exp_pos _).le)).trans (secondExp hp hq _)) (hf x).1

lemma lower (Q : Word s → Word n) (hQ : MapDegreeLE d Q)
    (he : (2:ℝ)^(d+2) * p = 2) (a : Params s (d+2)) :
    0 ≤ uniformAverage (S Q p a) := by
  let b := fun i (v : Word (d+2)) => bitReal (Q (V v a) i)
  have eq (z : Word (d+2) × Word (d+2)) : S Q p a z =
      ∑ i, (b i z.1 * b i z.2 /8 - (if z.1=z.2 then b i z.1/8 else 0) -
        3/16*p*b i z.1) := by
    rcases z with ⟨v,w⟩
    by_cases e : v=w
    · subst w
      simp only [S,score,if_true]
      apply sum_congr rfl
      intro i _
      unfold b bitReal
      split <;> ring
    simp [S,score,cost,b,e]
  rw [show S Q p a = _ from funext eq,avsum]
  apply sum_nonneg
  intro i _
  let U := univ.filter fun v => Q (V v a) i = 1
  have hk : ∑ v, b i v = (U.card : ℝ) := by simp [b,bitReal,U]
  unfold uniformAverage
  apply div_nonneg _ (by positivity)
  rw [Fintype.sum_prod_type]
  simp_rw [sum_sub_distrib,← sum_div,← mul_sum,sum_ite_eq,if_pos (mem_univ _),
    sum_const,card_univ,nsmul_eq_mul]
  rw [← sum_mul,hk]
  have hcard : (Fintype.card (Word (d+2)) : ℝ) = 2^(d+2) := by simp [Word,ZMod.card]
  rw [hcard]
  simp_rw [← sum_div,← mul_sum,hk]
  have hr : U.card = 0 ∨ 4 ≤ U.card :=
    nonzero (fun v => Q (V v a) i) (Restrict91.restrictDegree _ (hQ i) a.1 a.2)
  rcases hr with h|h
  · simp [h]
  have h' : (4 : ℝ) ≤ U.card := by exact_mod_cast h
  nlinarith [congrArg (fun x : ℝ => x * U.card) he]

lemma complete (Q : Word s → Word n) (hQ : MapDegreeLE d Q)
    (hp : 0 < p) (hq : p < 1) (he : (2:ℝ)^(d+2) * p = 2) :
    overlap (samplerMass Q) (bernoulliProductMass p n) ^ (2^(d+2) : ℕ) ≤
      exp (n * (-p^2/64)) := by
  obtain ⟨f,hf,hf',hc⟩ := clip hp hq Q
  rw [← hf']
  apply (cubeLower (d+2) f hf).trans
  let G := fun (a : Params s (d+2)) z => W f a * exp (S Q p a z)
  have hm (a : Params s (d+2)) : W f a ≤ uniformAverage (G a) := by
    have h := exponential (S Q p a) 0 (lower Q hQ he a)
    rw [exp_zero] at h
    unfold G
    rw [avmul]
    exact le_mul_of_one_le_right (prod_nonneg fun i _ => (hf _).1) h
  have hb := avmono hm
  rw [swap G] at hb
  have hw : uniformAverage (fun z => uniformAverage (fun a => G a z)) ≤ exp (n * (-p^2/64)) :=
    (avmono (g:=fun _ => exp (n * (-p^2/64))) (fun z => weighted hp hq Q f hf hc z)).trans_eq (avconst _)
  have hh : uniformAverage (W (s:=s) (t:=d+2) f) = cubeAverage (d+2) f := avpair _
  rw [← hh]
  exact hb.trans hw

end Occupancy92
open Amplify89 Occupancy92 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution (d : ℕ) (hd : 1 ≤ d) (n s : ℕ) (hn : 1 ≤ n)
    (Q : Word s → Word n) (hQ : MapDegreeLE d Q) :
    overlap (samplerMass Q) (bernoulliProductMass ((2 : ℝ) ^ (-((d : ℤ) + 1))) n) ≤
      Real.exp (-((2 : ℝ) ^ (-3 * (d : ℤ) - 10)) * n) := by
  clear hn hd
  let p := (2:ℝ)^(-((d:ℤ)+1))
  have hp : 0 < p := by unfold p; positivity
  have hq : p < 1 := by
    unfold p
    exact zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  have he : (2:ℝ)^(d+2) * p = 2 := by
    unfold p
    rw [← zpow_natCast,← zpow_add₀ (by norm_num),show ((d+2:ℕ):ℤ) + -((d:ℤ)+1) = 1 by omega,zpow_one]
  apply (pow_le_pow_iff_left₀ (by unfold overlap samplerMass uniformAverage bernoulliProductMass
                                  apply sum_nonneg
                                  intro i _
                                  apply le_min (by positivity)
                                  exact bernPos hp hq i)
    (Real.exp_pos _).le (show (2:ℕ)^(d+2) ≠ 0 by positivity)).mp
  refine (complete Q hQ hp hq he).trans_eq ?_
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  have e : (2:ℝ)^(d+2) * (2:ℝ)^(-3*(d:ℤ)-10) = p^2/64 := by
    unfold p
    rw [← zpow_natCast,← zpow_add₀ (by norm_num),← zpow_natCast ((2:ℝ)^(-((d:ℤ)+1))),
      ← zpow_mul,show (64:ℝ) = 2^(6:ℤ) by norm_num,← zpow_sub₀ (by norm_num)]
    congr 1
    omega
  linarith [congrArg (fun x : ℝ => x * n) e]

end
