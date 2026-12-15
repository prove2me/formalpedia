-- Prove2me | solution 1 for MayersUSQC.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:56:48.998859+00:00
-- url     : https://prove2.me/submissions/afb8f5c0-12ec-4c83-810b-499f140483ad

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified

open MayersUSQC Matrix
open scoped ComplexOrder

private abbrev Bit := ZMod 2
private noncomputable def χ (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bitCases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

private lemma chiAdd (x y : Bit) : χ (x + y) = χ x * χ y := by
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    simp [χ, CharTwo.add_eq_zero]

private lemma chiStar (x : Bit) : star (χ x) = χ x := by unfold χ; split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma chiDot (x y : ι → Bit) : χ (x ⬝ᵥ y) = ∏ i, χ (x i * y i) := by
  unfold dotProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chiAdd, ih]

private lemma orth (y : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) = if y = 0 then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  split
  · rename_i h
    simp [h, χ]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change y i ≠ 0 at hi
    simp_rw [chiDot]
    rw [← Fintype.prod_sum (fun j (b : Bit) => χ (b * y j))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv (fun b => χ (b * y i)), Fin.sum_univ_two]
    change χ (0 * y i) + χ (1 * y i) = 0
    simp [χ, hi]

private lemma delta (y z : ι → Bit) :
    ∑ x : ι → Bit, χ (x ⬝ᵥ y) * χ (x ⬝ᵥ z) =
      if y = z then (Fintype.card (ι → Bit) : ℂ) else 0 := by
  have eq : y + z = 0 ↔ y = z := by simp [funext_iff, CharTwo.add_eq_zero]
  simp_rw [← chiAdd, ← dotProduct_add, orth, eq]

variable {r m : ℕ} (F : Matrix (Fin r) ι Bit) (K : Matrix (Fin m) ι Bit)
  (s : Fin r → Bit)

private lemma fiberFourier (k : Fin m → Bit) (z : ι → Bit) :
    ((Fintype.card (Fin r → Bit) : ℂ) * Fintype.card (Fin m → Bit)) *
      (∑ x ∈ consistentSK F K s k, χ (z ⬝ᵥ x)) =
    ∑ u : Fin r → Bit, ∑ w : Fin m → Bit,
      (χ (u ⬝ᵥ s) * χ (w ⬝ᵥ k)) *
        ∑ x : ι → Bit, χ (x ⬝ᵥ (u ᵥ* F + w ᵥ* K + z)) := by
  unfold consistentSK
  rw [Finset.sum_filter, Finset.mul_sum]
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2,u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r → Bit)))]
  apply Finset.sum_congr rfl
  intro x _
  have he (u : Fin r → Bit) (w : Fin m → Bit) :
      χ (u ⬝ᵥ s) * χ (w ⬝ᵥ k) * χ (x ⬝ᵥ (u ᵥ* F + w ᵥ* K + z)) =
        (χ (u ⬝ᵥ (F *ᵥ x)) * χ (u ⬝ᵥ s)) *
        (χ (w ⬝ᵥ (K *ᵥ x)) * χ (w ⬝ᵥ k)) * χ (z ⬝ᵥ x) := by
    rw [dotProduct_comm x, add_dotProduct, add_dotProduct, chiAdd, chiAdd,
      dotProduct_mulVec, dotProduct_mulVec]
    ring
  simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, delta]
  by_cases hf : F *ᵥ x = s <;> by_cases hk : K *ᵥ x = k <;> simp [hf,hk]

private lemma fiberSame (k k' : Fin m → Bit) (z : ι → Bit) (hz : z ∉ kCombos F K) :
    ∑ x ∈ consistentSK F K s k, χ (z ⬝ᵥ x) =
    ∑ x ∈ consistentSK F K s k', χ (z ⬝ᵥ x) := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin r → Bit) : ℂ) *
    Fintype.card (Fin m → Bit) ≠ 0 by simp [Bit, ZMod.card])
  rw [fiberFourier, fiberFourier]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · simp [hw]
  · have hn : u ᵥ* F + w ᵥ* K + z ≠ 0 :=
      fun h => hz ⟨u,w,hw,funext fun i => (CharTwo.add_eq_zero.mp (congrFun h i : (u ᵥ* F + w ᵥ* K) i + z i = 0)).symm⟩
    rw [orth, if_neg hn, mul_zero, mul_zero]

private lemma qubitChange (x y : Bit) (a : Bool) :
    qubitState x a y = ∑ b : Bit,
      χ (b*x) * ((Real.sqrt 2 : ℂ)⁻¹ * qubitState b (!a) y) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv _, Fin.sum_univ_two]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have h0 : (ZMod.finEquiv 2).toEquiv 0 = 0 := rfl
  have h1 : (ZMod.finEquiv 2).toEquiv 1 = 1 := rfl
  rw [h0, h1]
  rcases bitCases x with rfl | rfl <;> rcases bitCases y with rfl | rfl <;>
    cases a <;> simp [qubitState, χ] <;> field_simp <;> ring_nf <;> simp [hs]

private lemma weightTriangle (b c h : ι → Bit) :
    hammingWt (b+c) ≤ hamDist b h + hamDist c h := by
  unfold hammingWt hamDist
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
    Pi.add_apply, ne_eq, CharTwo.add_eq_zero] at hi ⊢
  by_cases he : b i = h i
  · exact Or.inr (fun e => hi (he.trans e.symm))
  · exact Or.inl he

private lemma operatorSum {I : Type} [Fintype I] (M : Matrix I I ℂ) (hm : M.IsHermitian)
    (ψ : (ι → Bit) → I → ℂ) (h : ι → Bit) (d : ℝ)
    (hv : ∀ b, d ≤ (hamDist b h : ℝ) → M *ᵥ ψ b = 0)
    (hd : dWGe F K (2*d)) (k k' : Fin m → Bit) :
    let state := fun x : ι → Bit => ∑ b : ι → Bit, χ (b ⬝ᵥ x) • ψ b
    ∑ x ∈ consistentSK F K s k, expectation (state x) M =
    ∑ x ∈ consistentSK F K s k', expectation (state x) M := by
  intro state
  let B := fun b c => star (ψ b) ⬝ᵥ (M *ᵥ ψ c)
  have he (l : Fin m → Bit) :
      ∑ x ∈ consistentSK F K s l, expectation (state x) M =
        ∑ b, ∑ c, B b c * ∑ x ∈ consistentSK F K s l, χ ((b+c) ⬝ᵥ x) := by
    have ex (x : ι → Bit) : expectation (state x) M =
        ∑ b, ∑ c, B b c * χ ((b+c) ⬝ᵥ x) := by
      unfold expectation state
      rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [star_smul, chiStar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, add_dotProduct, chiAdd]
      unfold B
      ring
    simp_rw [ex, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he, he]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : d ≤ (hamDist c h : ℝ)
  · simp [B, hv c hc]
  by_cases hb : d ≤ (hamDist b h : ℝ)
  · have bz : B b c = 0 := by
      unfold B
      rw [dotProduct_mulVec, ← show Mᴴ = M from hm, ← star_mulVec, hv b hb]
      simp
    simp [bz]
  have hout : b+c ∉ kCombos F K := by
    intro hmem
    have ht : (hammingWt (b+c) : ℝ) ≤ (hamDist b h : ℝ) + hamDist c h := by
      exact_mod_cast weightTriangle b c h
    linarith [hd _ hmem]
  rw [fiberSame F K s k k' (b+c) hout]

variable {N : ℕ}
private def fill (E : Finset (Fin N)) (g : Fin N → Bit) (x : E → Bit) (i : Fin N) :=
  if hi : i ∈ E then x ⟨i,hi⟩ else g i

private lemma basis (E : Finset (Fin N)) (g : Fin N → Bit) (a : Fin N → Bool) (x : E → Bit) :
    bb84 (fill E g x) a =
      ∑ b : E → Bit, χ (b ⬝ᵥ x) • ((∏ _i : E, (Real.sqrt 2 : ℂ)⁻¹) •
        bb84 (fill E g b) (fun i => if i ∈ E then !a i else a i)) := by
  funext y
  have split (z : E → Bit) (t : Fin N → Bool) :
      bb84 (fill E g z) t y = (∏ i : E, qubitState (z i) (t i) (y i)) *
      ∏ i : {j // j ∉ E}, qubitState (g i) (t i) (y i) := by
    unfold bb84
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ E)]
    congr 1
    · exact Finset.prod_congr (by ext; simp) fun i _ => by simp [fill, i.property]
    · exact Finset.prod_congr rfl fun i _ => by simp [fill, i.property]
  rw [split, Finset.sum_apply]
  conv_lhs =>
    lhs
    enter [2,i]
    rw [qubitChange]
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.smul_apply, smul_eq_mul, split, chiDot, Finset.prod_mul_distrib]
  have ho (i : {j // j ∉ E}) : i.val ∉ E := i.property
  simp [ho]
  ring

variable {rule : CodeRule N} {J : Type} [Fintype J]
private lemma equalSum (A : EveBobAttack N rule J) (v : ModView N rule J) (d : ℝ)
    (hssp : ViewStrongSmallSphere rule A v d)
    (hdW : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2*d))
    (g : Fin N → Bit) (hg : ∀ i, i ∉ v.1.1.toPub.keySet → v.1.1.gEbar i = some (g i))
    (k k' : Bits (modLen rule v)) :
    let q := v.1.1
    let E := q.toPub.keySet
    let value := fun x : E → Bit => expectation (bb84 (fill E g x) q.a) (A.M v.1 v.2)
    ∑ x ∈ consistentSK (rule.F q.toPub) v.1.2.2 v.1.2.1 k, value x =
    ∑ x ∈ consistentSK (rule.F q.toPub) v.1.2.2 v.1.2.1 k', value x := by
  intro q E value
  let h : E → Bit := fun i => (q.h i).getD 0
  let θ := fun i => if i ∈ E then !q.a i else q.a i
  let ψ := fun b : E → Bit => (∏ _i : E, (Real.sqrt 2 : ℂ)⁻¹) • bb84 (fill E g b) θ
  have hv (b : E → Bit) (hb : d ≤ (hamDist b h : ℝ)) : A.M v.1 v.2 *ᵥ ψ b = 0 := by
    have ha : θ = fun i => if i ∈ E then q.bt i else q.a i := by
      funext i
      unfold θ
      split
      · rename_i hi
        obtain ⟨hi,hr⟩ := Finset.mem_sdiff.mp hi
        have he := (Finset.mem_filter.mp hi).2
        change q.a i = flipOutside q.bt q.R i at he
        change i ∉ q.R at hr
        simp [he, flipOutside, hr]
      · rfl
    have he : hamDist b h ≤ distOn E (fill E g b) q.h := by
      apply Finset.card_le_card_of_injOn (fun i : E => i.val) _ (Subtype.val_injective.injOn)
      intro i hi
      refine Finset.mem_filter.mpr ⟨i.property, ?_⟩
      intro eq
      apply (Finset.mem_filter.mp hi).2
      simp [h, eq, fill, i.property]
    have hout (i : Fin N) (hi : i ∉ E) : q.gEbar i = some (fill E g b i) := by
      simpa [fill, hi] using hg i hi
    unfold ψ
    rw [Matrix.mulVec_smul, ha, hssp _ hout (hb.trans (by exact_mod_cast he)), smul_zero]
  have eq := operatorSum (rule.F q.toPub) v.1.2.2 v.1.2.1 (A.M v.1 v.2)
    (A.M_psd _ _).isHermitian ψ h d hv hdW k k'
  unfold value
  simp_rw [basis E g q.a]
  exact eq

open Classical in
private noncomputable def innerBlock (P : Params) (A : EveBobAttack N rule J)
    (q : ModPre N) (g : Fin N → Bit) (gE : q.toPub.keySet → Bit) (x : KeyView (ModView N rule J) (modLen rule)) : ℝ :=
  let t := rule.F q.toPub *ᵥ gE
  ∑ K : Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet Bit, ∑ j : J,
    let v : ModView N rule J := (⟨q,t,K⟩, j)
    if (⟨v, K *ᵥ gE⟩ : KeyView (ModView N rule J) (modLen rule)) = x then
      tapePrior P.pT q.R * ((2:ℝ) ^ (rule.m0 q.toPub * q.toPub.nE))⁻¹ *
        (expectation (bb84 g q.a) (A.M v.1 j)).re
    else 0

private noncomputable def block (P : Params) (A : EveBobAttack N rule J)
    (q : ModPre N) (g : Fin N → Bit) := innerBlock P A q g (fun i => g i.1)

private lemma blockHit (P : Params) (A : EveBobAttack N rule J)
    (q : ModPre N) (g : Fin N → Bit) (x : q.toPub.keySet → Bit)
    (t : Fin (rule.r q.toPub) → Bit) (K : Matrix (Fin (rule.m0 q.toPub)) q.toPub.keySet Bit)
    (j : J) (k : Bits (rule.m0 q.toPub)) :
    block P A q (fill q.toPub.keySet g x) ⟨(⟨q,t,K⟩,j),k⟩ =
      if rule.F q.toPub *ᵥ x = t ∧ K *ᵥ x = k then
        tapePrior P.pT q.R * ((2:ℝ) ^ (rule.m0 q.toPub * q.toPub.nE))⁻¹ *
          (expectation (bb84 (fill q.toPub.keySet g x) q.a) (A.M ⟨q,t,K⟩ j)).re
      else 0 := by
  classical
  have hr : (fun i : q.toPub.keySet => fill q.toPub.keySet g x i.1) = x := by
    funext i
    simp [fill, i.property]
  unfold block
  rw [hr]
  unfold innerBlock
  dsimp only
  rw [Fintype.sum_eq_single K]
  · rw [Fintype.sum_eq_single j]
    · by_cases ht : rule.F q.toPub *ᵥ x = t
      · subst t
        by_cases hk : K *ᵥ x = k
        · subst k
          rw [if_pos (by rfl), if_pos ⟨rfl,rfl⟩]
        · rw [if_neg (by intro e; exact hk (eq_of_heq (Sigma.mk.inj e).2)), if_neg (fun h => hk h.2)]
      · rw [if_neg (by
          intro e
          have ee := congrArg (fun y => y.1.1) e
          exact ht (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj ee).2))), if_neg (fun h => ht h.1)]
    · intro j' hj
      exact if_neg fun e => hj (congrArg (fun y => y.1.2) e)
  · intro K' hK
    apply Finset.sum_eq_zero
    intro j' _
    apply if_neg
    intro e
    have eq := congrArg (fun y => y.1.1) e
    exact hK (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj eq).2))

private lemma blockSum (P : Params) (A : EveBobAttack N rule J)
    (v : ModView N rule J) (d : ℝ) (hssp : ViewStrongSmallSphere rule A v d)
    (hdW : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2*d))
    (q : ModPre N) (g : Fin N → Bit)
    (hg : ∀ i, i ∉ q.toPub.keySet → q.gEbar i = some (g i))
    (k k' : Bits (modLen rule v)) :
    ∑ x : q.toPub.keySet → Bit, block P A q (fill q.toPub.keySet g x) ⟨v,k⟩ =
    ∑ x : q.toPub.keySet → Bit, block P A q (fill q.toPub.keySet g x) ⟨v,k'⟩ := by
  classical
  by_cases he : q = v.1.1
  · subst q
    obtain ⟨⟨q, t, K⟩, j⟩ := v
    have hs := equalSum A (⟨q,t,K⟩,j) d hssp hdW g hg k k'
    have hr := congrArg Complex.re hs
    dsimp only at hr
    rw [Complex.re_sum, Complex.re_sum] at hr
    dsimp only
    conv_lhs =>
      enter [2,x]
      rw [blockHit P A q g x t K j k]
    conv_rhs =>
      enter [2,x]
      rw [blockHit P A q g x t K j k']
    unfold consistentSK at hr
    rw [Finset.sum_filter, Finset.sum_filter] at hr
    have hh := congrArg (fun z => tapePrior P.pT q.R *
      ((2:ℝ) ^ (rule.m0 q.toPub * q.toPub.nE))⁻¹ * z) hr
    simp only [Finset.mul_sum, mul_ite, mul_zero] at hh
    refine Eq.trans ?_ (hh.trans ?_) <;> apply Finset.sum_congr rfl <;> intro x _ <;> split <;> rfl
  · have hz (g' : Fin N → Bit) (l : Bits (modLen rule v)) :
        block P A q g' ⟨v,l⟩ = 0 := by
      unfold block innerBlock
      refine Finset.sum_eq_zero fun K _ => Finset.sum_eq_zero fun j _ => ?_
      exact if_neg fun eq => he (congrArg (fun y => y.1.1.1) eq)
    simp_rw [hz]

private lemma sumSplit (E : Finset (Fin N)) (f f' : (Fin N → Bit) → ℝ)
    (hs : ∀ g : Fin N → Bit, ∑ x : E → Bit, f (fill E g x) =
      ∑ x : E → Bit, f' (fill E g x)) : ∑ g, f g = ∑ g, f' g := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ E) (fun _ => Bit)
  rw [← Equiv.sum_comp e.symm f, ← Equiv.sum_comp e.symm f',
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (f := fun x y => f' (e.symm (x,y)))]
  apply Finset.sum_congr rfl
  intro y _
  have he (x : E → Bit) : e.symm (x,y) = fill E (e.symm (0,y)) x := by
    funext i
    by_cases hi : i ∈ E <;> simp [e, Equiv.piEquivPiSubtypeProd, fill, hi]
  refine Eq.trans ?_ ((hs (e.symm (0,y))).trans ?_)
  · exact Finset.sum_congr rfl fun x _ => congrArg f (he x)
  · exact Finset.sum_congr rfl fun x _ => congrArg f' (he x).symm

private lemma joint (P : Params) (A : EveBobAttack N rule J)
    (v : ModView N rule J) (d : ℝ) (hssp : ViewStrongSmallSphere rule A v d)
    (hdW : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2*d))
    (k k' : Bits (modLen rule v)) :
    modLaw P rule A ⟨v,k⟩ = modLaw P rule A ⟨v,k'⟩ := by
  unfold modLaw
  refine Finset.sum_congr rfl fun bt _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun R _ => ?_
  let f (l : Bits (modLen rule v)) (g : Fin N → Bit) (h : Outcome N) :=
    block P A (modPre bt a R g h) g ⟨v,l⟩
  change ∑ g, ∑ h, f k g h = ∑ g, ∑ h, f k' g h
  rw [Finset.sum_comm, Finset.sum_comm (f := f k')]
  apply Finset.sum_congr rfl
  intro h _
  let E := (pubPre a (flipOutside bt R) R 0 h).keySet
  apply sumSplit E
  intro g
  let q := modPre bt a R g h
  have he (x : E → Bit) : modPre bt a R (fill E g x) h = q := by
    unfold q modPre
    congr 1
    funext i
    change (if i ∈ E then none else some (fill E g x i)) = if i ∈ E then none else some (g i)
    by_cases hi : i ∈ E <;> simp [hi, fill]
  have hg (i : Fin N) (hi : i ∉ q.toPub.keySet) : q.gEbar i = some (g i) := by
    change (if i ∈ q.toPub.keySet then none else some (g i)) = _
    rw [if_neg hi]
  unfold f
  simp_rw [he]
  exact blockSum P A v d hssp hdW q g hg k k'

theorem solution (N : ℕ) (P : Params) (_hpT : 0 ≤ P.pT) (_hpT1 : P.pT ≤ 1) (rule : CodeRule N)
    {J : Type} [Fintype J] (A : EveBobAttack N rule J) (v : ModView N rule J) (d : ℝ)
    (hv : 0 < probView (modLaw P rule A) v) (hssp : ViewStrongSmallSphere rule A v d)
    (hdW : dWGe (rule.F v.1.1.toPub) v.1.2.2 (2 * d)) (k : Bits (modLen rule v)) :
    condKey (modLaw P rule A) ⟨v, k⟩ = ((2 : ℝ) ^ modLen rule v)⁻¹ := by
  have hm : probView (modLaw P rule A) v =
      (2 : ℝ) ^ modLen rule v * modLaw P rule A ⟨v,k⟩ := by
    unfold probView
    calc
      _ = ∑ _l : Bits (modLen rule v), modLaw P rule A ⟨v,k⟩ :=
        Finset.sum_congr rfl fun l _ => joint P A v d hssp hdW l k
      _ = _ := by simp [Bits, ZMod.card]
  unfold condKey
  apply (div_eq_iff hv.ne').mpr
  rw [hm, inv_mul_cancel_left₀ (by positivity)]
