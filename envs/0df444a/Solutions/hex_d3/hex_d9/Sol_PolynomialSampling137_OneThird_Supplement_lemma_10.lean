-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T10:36:04.153528+00:00
-- url     : https://prove2.me/submissions/68cb398c-abd6-4810-a6f9-ae54b9296a25

import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
import Definitions.hex_da.hex_ea.Def_PolynomialSampling137_OneThird_Supplement_BinaryFields

noncomputable section
open PolynomialSampling137.OneThird Finset
namespace Amplify89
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

lemma repeatZero (F : Word (d+1) → Word n) (hF : MapDegreeLE d F)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (2^(d+1))) (hs : ∀ v, F v ∈ T) :
    ∃ v, v ≠ 0 ∧ F v = F 0 := by
  classical
  let c := fun y => ∑ v : Word (d+1), if F v = y then (1:B) else 0
  let U := univ.filter (fun y => c y = 1)
  have ev (g : Word n → B) : ∑ y ∈ U, g y = ∑ v, g (F v) := by
    calc
      _ = ∑ y, c y * g y := by
        unfold U
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        rcases bits (c y) with e|e <;> simp [e]
      _ = _ := by
        unfold c
        simp_rw [sum_mul]
        rw [sum_comm]
        simp
  have hi : U ⊆ univ.image F := by
    intro y hy
    by_contra hn
    have he : ∀ v, F v ≠ y := by simpa using hn
    have h := (mem_filter.mp hy).2
    simp [c,he] at h
  by_contra! h
  apply hT U
  · intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp (hi hy)
    exact hs v
  · refine ⟨F 0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    unfold c
    rw [sum_eq_single 0]
    · simp
    · intro v _ hv
      simp [h v hv]
    · simp
  · rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    have h1 := ev (fun _ => 1)
    simpa [Word,B,ZMod.card,show (2 : ZMod 2) = 0 by decide] using h1
  · apply (card_le_card hi).trans
    exact card_image_le.trans (by simp [Word,ZMod.card])
  · funext i
    rw [Finset.sum_apply,Pi.zero_apply,ev (fun y => y i)]
    simpa using coord (fun x : Word (d+1) => x) (fun _ => 1) vanish (fun v => F v i) (hF i)

variable {t : ℕ}

def axis (i : Fin t) : Word t := fun k => if k = i then 1 else 0
def basis (v : Word t) (j i : Fin t) := if i = j then v else axis i

lemma base (a : Params s t) : V 0 a = a.1 := by funext k; simp [V,cubeVertex]
lemma stepV (i : Fin t) (a : Params s t) : V (axis i) a = a.1 + a.2 i := by
  funext k
  simp [V,cubeVertex,axis]

lemma frame (v : Word t) (j : Fin t) (hj : v j = 1) (g : Params s t → ℝ) :
    uniformAverage (fun a : Params s t => g (a.1, fun i => V (basis v j i) a)) =
      uniformAverage g := by
  let L := fun a : Params s t => (a.1, fun i => V (basis v j i) a)
  have hi : Function.Injective L := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have e : x = y := congrArg Prod.fst he
    subst y
    have hh (i) : V (basis v j i) (x,h) = V (basis v j i) (x,k) :=
      congrFun (congrArg Prod.snd he) i
    have heq (i) (hi : i ≠ j) : h i = k i := by
      simpa [basis,hi,stepV] using hh i
    congr 1
    funext i
    by_cases h' : i = j
    · subst i
      funext b
      have hb := congrFun (hh j) b
      simp only [basis,ite_true,V,cubeVertex,add_right_inj] at hb
      rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => v i * k i b) (mem_univ j),
        hj,one_mul,one_mul] at hb
      have et : ∑ i ∈ univ.erase j, v i * h i b = ∑ i ∈ univ.erase j, v i * k i b := by
        apply sum_congr rfl
        intro i hi'
        rw [heq i (mem_erase.mp hi').1]
      rw [et] at hb
      exact add_right_cancel hb
    · exact heq i h'
  exact uniform L (fun a b => Prod.ext rfl (funext fun i => linearV _ a b))
    (Finite.surjective_of_injective hi) g

lemma cut (v : Word t) (j : Fin t) (hj : v j = 1) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a : Params s t) :
    W f a ≤ f a.1 * ∏ i, f (V (basis v j i) a) := by
  have coordj (i) : basis v j i j = if i = j then 1 else 0 := by
    by_cases hi : i=j <;> simp [basis,hi,axis,hj,Ne.symm]
  have same (i) : basis v j i i = 1 := by
    by_cases hi : i=j <;> simp [basis,hi,axis,hj]
  have hi : Function.Injective (basis v j) := by
    intro i l h
    by_cases e : i=j
    · subst i
      have hx := congrFun h j
      by_contra hn
      simp [coordj,Ne.symm hn] at hx
    by_cases e' : l=j
    · subst l
      have hx := congrFun h j
      simp [coordj,e] at hx
    have hx := congrFun h i
    simpa [basis,axis,e,e'] using hx
  have hn : (0:Word t) ∉ univ.image (basis v j) := by
    intro hm
    obtain ⟨i,_,h⟩ := mem_image.mp hm
    have he := same i
    simp [h] at he
  have hsub : W f a ≤ ∏ u ∈ insert 0 (univ.image (basis v j)), f (V u a) :=
    prod_le_prod_of_subset_of_le_one (subset_univ _) (fun i _ => (hf _).1) (fun i _ _ => (hf _).2)
  rwa [prod_insert hn,prod_image hi.injOn,base] at hsub

lemma avprod (w : Fin t → Word s → ℝ) :
    uniformAverage (fun h : Fin t → Word s => ∏ i, w i (h i)) =
      ∏ i, uniformAverage (w i) := by
  unfold uniformAverage
  rw [← Fintype.prod_sum w,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

lemma thinning (Q : Word s → Word n) (ν : Word n → ℝ)
    (hν : IsSubprobability ν) (hdom : ∀ y, ν y ≤ samplerMass Q y) :
    ∃ f : Word s → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      uniformAverage f = ∑ y, ν y ∧ (∀ x, ν (Q x) = 0 → f x = 0) ∧
      ∀ y, uniformAverage (fun x => if Q x = y then f x else 0) = ν y := by
  let f := fun x => ν (Q x) / samplerMass Q (Q x)
  have h (y) : uniformAverage (fun x => if Q x = y then f x else 0) = ν y := by
    have he (x) : (if Q x = y then f x else 0) =
        ν y / samplerMass Q y * (if Q x = y then 1 else 0) := by
      by_cases e : Q x = y <;> simp [f,e]
    simp_rw [he]
    rw [avmul]
    change ν y / samplerMass Q y * samplerMass Q y = _
    by_cases e : samplerMass Q y = 0
    · simp [le_antisymm ((hdom y).trans_eq e) (hν.1 y)]
    exact div_mul_cancel₀ _ e
  refine ⟨f,?_,?_,fun x e => by simp [f,e],h⟩
  · intro x
    have hl := hν.1 (Q x)
    have hm := hl.trans (hdom _)
    refine ⟨div_nonneg hl hm,?_⟩
    unfold f
    rcases hm.eq_or_lt with e|e
    · simp [← e]
    exact (div_le_one e).mpr (hdom _)
  · simp_rw [← h]
    rw [← avsum]
    simp

def event (Q : Word s → Word n) (f : Word s → ℝ) (v : Word t) (a : Params s t) :=
  if Q (V v a) = Q a.1 then W f a else 0

lemma eventBound (Q : Word s → Word n) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (θ : ℝ) (ht : ∀ y, uniformAverage (fun x => if Q x = y then f x else 0) ≤ θ)
    (v : Word t) (hv : v ≠ 0) :
    uniformAverage (event Q f v) ≤ θ * uniformAverage f ^ t := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : v j = 1 := (bits _).resolve_left hj
  have hp : 0 ≤ uniformAverage f :=
    div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
  let w := fun (x : Word s) (i : Fin t) (y : Word s) =>
    if i = j then (if Q y = Q x then f y else 0) else f y
  let g := fun a : Params s t => f a.1 * ∏ i, w a.1 i (a.2 i)
  have bound (a : Params s t) : event Q f v a ≤ g (a.1,fun i => V (basis v j i) a) := by
    by_cases he : Q (V v a) = Q a.1
    · have h (i) : w a.1 i (V (basis v j i) a) = f (V (basis v j i) a) := by
        by_cases e : i=j <;> simp [w,e,basis,he]
      simp only [event,if_pos he,g,h]
      exact cut _ _ hj' _ hf _
    · have h : w a.1 j (V (basis v j j) a) = 0 := by simp [w,basis,he]
      simp only [event,if_neg he,g,prod_eq_zero (f:=fun i => w a.1 i (V (basis v j i) a)) (mem_univ j) h,mul_zero,le_refl]
  refine (avmono bound).trans ((frame v j hj' g).le.trans ?_)
  rw [avpair]
  have hw (x : Word s) : uniformAverage (fun h : Fin t → Word s => g (x,h)) ≤
      (θ * uniformAverage f ^ (t-1)) * f x := by
    simp only [g]
    rw [avmul,avprod,mul_comm (f x),← mul_prod_erase _ _ (mem_univ j)]
    apply mul_le_mul_of_nonneg_right _ (hf x).1
    have he : ∏ i ∈ univ.erase j, uniformAverage (w x i) = uniformAverage f ^ (t-1) := by
      rw [prod_congr (g:=fun _ => uniformAverage f) rfl
        (fun i hi => by simp [w,(mem_erase.mp hi).1])]
      rw [prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [w] using ht (Q x)
  refine (avmono hw).trans_eq ?_
  rw [avmul,mul_assoc,← pow_succ,Nat.sub_add_cancel (by have := j.isLt; omega : 1 ≤ t)]

lemma collision (Q : Word s → Word n) (hQ : MapDegreeLE d Q)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (2^(d+1)))
    (ν : Word n → ℝ) (θ : ℝ) (hν : IsSubprobability ν)
    (hdom : ∀ y, ν y ≤ samplerMass Q y) (hs : SupportedOn ν T) (hθ : ∀ y, ν y ≤ θ) :
    (∑ y, ν y) ^ CollisionExponent d ≤ ((2 : ℝ) ^ (d + 1) - 1) * θ := by
  classical
  obtain ⟨f,hf,he,hz,hav⟩ := thinning Q ν hν hdom
  let S := (univ : Finset (Word (d+1))).erase 0
  have point (a : Params s (d+1)) : W f a ≤ ∑ v ∈ S, event Q f v a := by
    have hnn : 0 ≤ W f a := prod_nonneg fun i _ => (hf _).1
    have hn (v) (_ : v ∈ S) : 0 ≤ event Q f v a := by unfold event; split <;> simp [hnn]
    by_cases e : W f a = 0
    · rw [e]
      exact sum_nonneg hn
    have hs' (v) : Q (V v a) ∈ T := by
      by_contra h
      exact e (prod_eq_zero (mem_univ v) (hz _ (hs _ h)))
    obtain ⟨v,hv,hvv⟩ := repeatZero (fun v => Q (V v a))
      (fun i => Restrict91.restrictDegree _ (hQ i) a.1 a.2) T hT hs'
    rw [base] at hvv
    simpa only [event,if_pos hvv] using
      single_le_sum hn (show v ∈ S from mem_erase.mpr ⟨hv,mem_univ _⟩)
  let η := uniformAverage f
  have hcard : (S.card : ℝ) = 2^(d+1) - 1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),Nat.cast_sub (card_pos.mpr univ_nonempty)]
    simp [Word,ZMod.card]
  have ha : η^(2^(d+1)) ≤ ((2:ℝ)^(d+1)-1)*θ * η^(d+1) := by
    have hl : η^(2^(d+1)) ≤ uniformAverage (fun a : Params s (d+1) => W f a) := by
      rw [avpair]
      exact cubeLower _ f hf
    refine (hl.trans (avmono point)).trans ?_
    have swapS : uniformAverage (fun a => ∑ v ∈ S, event Q f v a) =
        ∑ v ∈ S, uniformAverage (event Q f v) := by
      unfold uniformAverage
      rw [sum_comm,sum_div]
    rw [swapS]
    refine (sum_le_sum fun v hv => eventBound Q f hf θ
      (fun y => (hav y).le.trans (hθ y)) v (mem_erase.mp hv).1).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hcard,mul_assoc]
  rw [← he]
  have hp : d+1 < 2^(d+1) := Nat.lt_two_pow_self
  have ht := (hν.1 0).trans (hθ 0)
  have hn : 0 ≤ η := (sum_nonneg (s:=univ) fun y _ => hν.1 y).trans_eq he.symm
  rcases hn.eq_or_lt with h|h
  · change η ^ CollisionExponent d ≤ _
    rw [← h,zero_pow (by unfold CollisionExponent; omega)]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ht
  · apply le_of_mul_le_mul_right _ (pow_pos h (d+1))
    change η ^ CollisionExponent d * η ^ (d+1) ≤ _
    rw [← pow_add,show CollisionExponent d + (d+1) = 2^(d+1) by unfold CollisionExponent; omega]
    exact ha

lemma sharp {π : Word n → ℝ} (hπ : IsLaw π) (T : Set (Word n))
    (hs : SupportedOn π T) (hT : NoShortEvenRelation T (2^(d+1)))
    (θ : ℝ) (hθ : ∀ y, π y ≤ θ) :
    BestOverlap d π ≤ min 1
     ((((2:ℝ)^(d+1)-1)*θ)^(1/(CollisionExponent d : ℝ))) := by
  apply csSup_le
  · let q := fun _ : Word 0 => (0 : Word n)
    refine ⟨overlap (samplerMass q) π,samplerMass q,⟨0,q,?_,rfl⟩,rfl⟩
    intro i
    refine ⟨0,by simp,by simp,?_⟩
    intro x
    simp [q]
  rintro _ ⟨_,⟨s,Q,hQ,rfl⟩,rfl⟩
  let ν := fun y => min (samplerMass Q y) (π y)
  have hp (y) : 0 ≤ ν y := le_min (by unfold samplerMass uniformAverage; positivity) (hπ.1 y)
  have hu : ∑ y, ν y ≤ 1 :=
    (sum_le_sum fun y _ => min_le_right (samplerMass Q y) (π y)).trans_eq hπ.2
  have hv : SupportedOn ν T := fun y hy =>
    le_antisymm ((min_le_right _ _).trans_eq (hs y hy)) (hp y)
  have ht (y) : ν y ≤ θ := (min_le_right _ _).trans (hθ y)
  have hn : 0 ≤ θ := (hp 0).trans (ht 0)
  have he : 0 < CollisionExponent d := by
    have h : d+1 < 2^(d+1) := Nat.lt_two_pow_self
    unfold CollisionExponent
    omega
  refine le_min hu ?_
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (x:=∑ y, ν y) (y:=((2:ℝ)^(d+1)-1)*θ)
    (z:=(CollisionExponent d : ℝ)) (sum_nonneg (fun y _ => hp y))
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hn) (by positivity)).mpr
  rw [Real.rpow_natCast]
  exact collision Q hQ T hT ν θ ⟨hp,hu⟩ (fun y => min_le_left _ _) hv ht

lemma minimum {π : Word n → ℝ} (hπ : IsLaw π) (T : Set (Word n))
    (hs : SupportedOn π T) (hT : NoShortEvenRelation T (2^(d+1)))
    (r : ℕ) (hθ : ∀ y, π y ≤ (2:ℝ)^(-(r:ℤ))) (hr : d+1 ≤ r)
    (he : π ∈ PolySources (d+1) n) : MinimumDegree (d+1) π := by
  refine ⟨he,?_⟩
  rintro m hm ⟨s,Q,hQ,heq⟩
  have hd : MapDegreeLE d Q := by
    intro i
    obtain ⟨P,hP,hml,hev⟩ := hQ i
    exact ⟨P,hP.trans (by omega),hml,hev⟩
  have h := collision Q hd T hT π _ ⟨hπ.1,hπ.2.le⟩ (fun y => (congrFun heq y).le) hs hθ
  rw [hπ.2,one_pow,zpow_neg,zpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at h
  have hu : (2:ℝ)^(d+1) ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
  linarith

open MvPolynomial in
lemma powerDegree {L : Type} [Field L] [CharP L 2] (A : Word s →+ L)
    (b : ℕ) (m : ℕ) (hm : m < 2^b) (g : L →+ B) :
    DegreeLE b (fun x => g (A x ^ m)) := by
  induction b generalizing m g with
  | zero =>
    have : m = 0 := by simpa using hm
    subst m
    simpa using Restrict91.reduce (t:=s) (d:=0) (C (g 1)) (by simp)
  | succ b ih =>
    rw [pow_succ] at hm
    let sqMap := (frobenius L 2).toAddMonoidHom
    by_cases h : m % 2 = 0
    · obtain ⟨P,hP,hml,he⟩ := ih (m/2) (by omega) (g.comp sqMap)
      refine ⟨P,hP.trans (Nat.le_succ _),hml,?_⟩
      intro x
      rw [he]
      change g ((A x ^ (m/2)) ^ 2) = g (A x ^ m)
      rw [← pow_mul,show m / 2 * 2 = m by omega]
    let e := fun i : Fin s => A (Pi.single i 1)
    let a := fun i => g.comp ((AddMonoidHom.mulRight (e i)).comp sqMap)
    choose P hP hml he using fun i => ih (m/2) (by omega) (a i)
    let R := ∑ i, X i * P i
    have hR : R.totalDegree ≤ b+1 := by
      apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_X,add_comm]
      exact Nat.add_le_add_right (hP i) _
    have evalR : (fun x => g (A x ^ m)) = fun x => eval x R := by
      funext x
      have hx : x = ∑ i, Pi.single i (x i) := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      have he' (i) : g ((A x ^ (m/2))^2 * A (Pi.single i (x i))) =
          x i * eval x (P i) := by
        rw [he]
        change _ = x i * g ((A x ^ (m/2))^2 * e i)
        rcases bits (x i) with hi|hi <;> simp [hi,e]
      unfold R
      rw [map_sum,show A x ^ m = (A x ^ (m/2))^2 * A x by
        rw [← pow_mul,← pow_succ,show m/2*2+1 = m by omega]]
      conv_lhs => rhs; rhs; rw [hx,map_sum]
      rw [mul_sum,map_sum]
      simp only [he',map_mul,eval_X]
    rw [evalR]
    exact Restrict91.reduce _ hR

variable {r : ℕ}

lemma readPower (K : BinaryField r) (x : K.Carrier) (k : ℕ) (hk : k < 2^d) (i : Fin r) :
    OddPowers K d x ⟨i.val + r*k, by
      have h := Nat.mul_le_mul_left r hk
      rw [Nat.mul_succ] at h
      omega⟩ = K.coords (x^(2*k+1)) i := by
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  simp [OddPowers,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]

lemma oddInj (K : BinaryField r) (d : ℕ) : Function.Injective (OddPowers K d) := by
  intro x y h
  apply K.coords.injective
  funext i
  have hx := readPower K x 0 (show 0 < 2^d by positivity) i
  rw [h,readPower K y 0 (show 0 < 2^d by positivity)] at hx
  simpa using hx.symm

lemma degree (K : BinaryField r) (d : ℕ) :
    MapDegreeLE (d+1) (fun x => OddPowers K d (K.coords.symm x)) := by
  let _ : CharP K.Carrier 2 := CharP.of_ringHom_of_ne_zero (algebraMap B K.Carrier) 2 (by decide)
  intro j
  have hr : 0 < r := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt j.isLt)
  have hl : j.val / r < 2^d := (Nat.div_lt_iff_lt_mul hr).mpr (j.isLt.trans_eq (Nat.mul_comm _ _))
  let i : Fin r := ⟨j.val % r,Nat.mod_lt _ hr⟩
  let g : K.Carrier →+ B := ((LinearMap.proj i).comp K.coords.toLinearMap).toAddMonoidHom
  exact powerDegree K.coords.symm.toLinearMap.toAddMonoidHom (d+1) (2 * (j.val/r)+1)
    (by rw [pow_succ]; omega) g

lemma impossible {L : Type} [Field L] [CharP L 2] {m : ℕ} (hm : 0 < m)
    (he : Even m) (f : Fin m → L) (hf : Function.Injective f)
    (ho : ∀ k : ℕ, 2*k+1 < m → ∑ j, f j ^ (2*k+1) = 0) : False := by
  have allPow (a : ℕ) (ha : a < m) : ∑ j, f j ^ a = 0 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases hz : a = 0
      · subst a
        simp [CharTwo.natCast_eq_ite,he]
      by_cases h : a % 2 = 0
      · have hsum := congrArg (frobenius L 2) (ih (a/2) (by omega) (by omega))
        rw [map_sum,map_zero] at hsum
        change ∑ j, (f j ^ (a/2))^2 = 0 at hsum
        simpa only [← pow_mul,show a/2*2 = a by omega] using hsum
      · simpa only [show 2*(a/2)+1 = a by omega] using ho (a/2) (by omega)
  have hc := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v:=fun _ => (1:L)) hf
    (fun i => by simpa only [one_mul] using allPow _ i.isLt)
  exact one_ne_zero (congrFun hc ⟨0,hm⟩)

lemma short (K : BinaryField r) (d : ℕ) :
    NoShortEvenRelation {y | 0 < OddPowerLaw K d y} (2 * 2^d) := by
  classical
  let _ : CharP K.Carrier 2 := CharP.of_ringHom_of_ne_zero (algebraMap B K.Carrier) 2 (by decide)
  intro A hs ha he hc hz
  have hh (y : A) : ∃ x, OddPowers K d x = y.val := by
    by_contra! h
    have hp : 0 < OddPowerLaw K d y.val := hs y.property
    simp [OddPowerLaw,UniformImage,uniformAverage,h] at hp
  choose x hx using hh
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f := fun i => x (e i)
  have hi : Function.Injective f := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hx,← hx (e j)]
    exact congrArg (OddPowers K d) h
  have ht : ∑ j, OddPowers K d (f j) = 0 := by
    simp only [f,hx]
    exact (Equiv.sum_comp e (fun y : A => y.val)).trans
      ((sum_finset_coe (fun y => y) A).trans hz)
  apply impossible (card_pos.mpr ha) he f hi
  intro k hk
  have hl : k < 2^d := by omega
  apply K.coords.injective
  rw [map_sum,map_zero]
  funext i
  rw [Finset.sum_apply]
  simp_rw [← readPower K _ k hl i]
  rw [← Finset.sum_apply,ht]
  rfl

lemma flatLaw (K : BinaryField r) (d : ℕ) :
    Flat r (OddPowerLaw K d) ∧ IsLaw (OddPowerLaw K d) ∧
    (∀ y, OddPowerLaw K d y ≤ (2:ℝ)^(-(r:ℤ))) ∧
    SupportedOn (OddPowerLaw K d) {y | 0 < OddPowerLaw K d y} ∧
    samplerMass (fun x => OddPowers K d (K.coords.symm x)) = OddPowerLaw K d := by
  classical
  let U := univ.image (OddPowers K d)
  have hk : Fintype.card K.Carrier = 2^r := by
    rw [Fintype.card_congr K.coords.toEquiv]
    simp [Word,ZMod.card]
  have hu : U.card = 2^r := (card_image_of_injective _ (oddInj K d)).trans (card_univ.trans hk)
  have e : OddPowerLaw K d = UniformOn U := by
    funext y
    by_cases h : y ∈ U
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      simp [OddPowerLaw,UniformImage,uniformAverage,(oddInj K d).eq_iff,UniformOn,h,hk,hu]
    · have hn : ∀ x, OddPowers K d x ≠ y := by simpa [U] using h
      simp [OddPowerLaw,UniformImage,uniformAverage,hn,UniformOn,h]
  have hp (y) : 0 ≤ OddPowerLaw K d y := by
    rw [e,UniformOn]
    split <;> positivity
  refine ⟨⟨U,hu,e⟩,⟨hp,?_⟩,?_,?_,?_⟩
  · rw [e]
    simp [UniformOn,hu]
  · intro y
    rw [e,UniformOn,hu,zpow_neg,zpow_natCast]
    split <;> norm_num
  · intro y hy
    exact le_antisymm (le_of_not_gt hy) (hp y)
  · funext y
    unfold samplerMass OddPowerLaw UniformImage uniformAverage
    rw [Fintype.card_congr K.coords.symm.toEquiv]
    congr 1
    exact Fintype.sum_equiv K.coords.symm.toEquiv _ _ (fun x => rfl)

end Occupancy92
open Occupancy92 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution (r d : ℕ) (K : BinaryField r) :
    Flat r (OddPowerLaw K d) ∧
    (∃ Q : Word r → Word (r * 2 ^ d), MapDegreeLE (d + 1) Q ∧
      samplerMass Q = OddPowerLaw K d) ∧
    NoShortEvenRelation {y | 0 < OddPowerLaw K d y} (2 * 2 ^ d) ∧
    BestOverlap d (OddPowerLaw K d) ≤ min 1
      ((((2 : ℝ) ^ (d + 1) - 1) * (2 : ℝ) ^ (-(r : ℤ))) ^
        (1 / (CollisionExponent d : ℝ))) ∧
    (d + 1 ≤ r → MinimumDegree (d + 1) (OddPowerLaw K d)) := by
  obtain ⟨hf,hπ,hθ,hs,he⟩ := flatLaw K d
  have hT := short K d
  rw [← pow_succ'] at hT
  exact ⟨hf,⟨_,degree K d,he⟩,short K d,sharp hπ _ hs hT _ hθ,
    fun hr => minimum hπ _ hs hT r hθ hr ⟨r,_,degree K d,he.symm⟩⟩

end
