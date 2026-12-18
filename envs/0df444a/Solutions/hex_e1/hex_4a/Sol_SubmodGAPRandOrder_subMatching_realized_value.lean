-- Prove2me | solution 1 for SubmodGAPRandOrder.subMatching_realized_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:52:33.464988+00:00
-- url     : https://prove2.me/submissions/5c4f7947-117d-4c37-a4c1-7500f3cb6cab

import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open SubmodGAPRandOrder Finset
private abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
private lemma swap_reveal {n : ℕ} (π : PermN n) (k a : Fin n) (L : ℕ)
    (hk : k.val < L) (ha : a.val < L) :
    revealed (π * Equiv.swap k a) L = revealed π L := by
  classical
  have pres (i : Fin n) : (Equiv.swap k a i).val < L ↔ i.val < L := by
    by_cases e : i = k
    · subst i; simp [hk,ha]
    by_cases e' : i = a
    · subst i; simp [hk,ha]
    simp [Equiv.swap_apply_of_ne_of_ne e e']
  ext x
  simp only [revealed,mem_image,mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(pres i).mpr hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Equiv.swap k a i,(pres i).mpr hi,by simp⟩

private lemma prefix_bound {n : ℕ} (k : Fin n) (g : PermN n → ℝ) (w : Finset (Fin n) → Fin n → ℝ)
    (B : ℝ) (hg : ∀ π, 0 ≤ g π)
    (hinv : ∀ π a, a ≤ k → g (π * Equiv.swap k a) = g π)
    (hbound : ∀ Q, ∑ i ∈ Q, w Q i ≤ B) :
    (∑ π, g π * w (revealed π (k.val+1)) (π k)) ≤
      (B / (k.val+1)) * ∑ π, g π := by
  classical
  let T := Iic k
  let Q (π : PermN n) := revealed π (k.val+1)
  have hQ (π : PermN n) : Q π = T.image π := by
    unfold Q revealed T
    apply congrArg (Finset.image π)
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_Iic,Nat.lt_succ_iff]
    rfl
  have hsym (a : Fin n) (ha : a ∈ T) :
      (∑ π, g π * w (Q π) (π k)) = ∑ π, g π * w (Q π) (π a) := by
    let E := Equiv.mulRight (Equiv.swap k a)
    have hh := Equiv.sum_comp E (fun π : PermN n => g π * w (Q π) (π k))
    rw [←hh]
    apply sum_congr rfl
    intro π _
    change g (π * Equiv.swap k a) * w (revealed (π * Equiv.swap k a) _) ((π * Equiv.swap k a) k) = _
    have ha' : a ≤ k := mem_Iic.mp ha
    rw [hinv _ _ ha',swap_reveal π k a _ (by omega) (by exact Nat.lt_succ_of_le ha')]
    simp [Q]
  have hh : (∑ a ∈ T, ∑ π, g π * w (Q π) (π k)) ≤ ∑ π, g π * B := by
    calc
      _ = ∑ a ∈ T, ∑ π, g π * w (Q π) (π a) := sum_congr rfl fun a ha => hsym a ha
      _ = ∑ π, g π * ∑ i ∈ Q π, w (Q π) i := by
        rw [sum_comm]
        apply sum_congr rfl
        intro π _
        rw [mul_sum, hQ, sum_image π.injective.injOn]
      _ ≤ _ := sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hbound _) (hg π)
  have hcard : T.card = k.val+1 := Fin.card_Iic k
  simp only [sum_const,nsmul_eq_mul,hcard,Nat.cast_add,Nat.cast_one,←sum_mul] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa [mul_comm,Q] using hh

private lemma sum_mass {D : Type} [Fintype D] (P : PMF D) : ∑ d, (P d).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [←ENNReal.toReal_sum (fun d _ => P.apply_ne_top d),h,ENNReal.toReal_one]

private lemma draw_prod {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D))
    (f : Fin n → Option D → ℝ) :
    (∑ o, (drawDist P o).toReal * ∏ i, f i (o i)) =
      ∏ i, ∑ d, (P i d).toReal * f i d := by
  simp only [drawDist,PMF.ofFintype_apply,ENNReal.toReal_prod,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (d : Option D) => (P i d).toReal * f i d)).symm

private lemma draw_one {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D))
    (k : Fin n) (f : Option D → ℝ) :
    (∑ o, (drawDist P o).toReal * f (o k)) = ∑ d, (P k d).toReal * f d := by
  have h := draw_prod P (fun i d => if i = k then f d else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h]
  have eq (i : Fin n) : (∑ d, (P i d).toReal * (if i=k then f d else 1)) =
      if i=k then ∑ d, (P i d).toReal*f d else 1 := by
    split <;> simp_all [sum_mass]
  simp only [eq,Fintype.prod_ite_eq']

private lemma run_mass {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (π : Equiv.Perm (Fin n)) (b : Bool) (o : Fin n → Option D) :
    runDist P (π,b,o) = PMF.uniformOfFintype _ π * (PMF.uniformOfFintype Bool b * drawDist (P π) o) := by
  classical
  simp [runDist, PMF.pure_apply, Prod.ext_iff, mul_ite]
  rw [Finset.sum_eq_single π]
  · cases b <;> simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp


private lemma average {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (f : Equiv.Perm (Fin n) → (Fin n → Option D) → ℝ) :
    SubmodGAPRandOrder.expect (runDist P) (fun r => f r.1 r.2.2) =
      ((Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹) * ∑ π, ∑ o, (drawDist (P π) o).toReal * f π o := by
  classical
  simp only [SubmodGAPRandOrder.expect,Fintype.sum_prod_type,Fintype.sum_bool,run_mass,
    PMF.uniformOfFintype_apply,Fintype.card_bool,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro o _
  ring

private lemma prob_avg {n : ℕ} {D : Type} [Fintype D] (P : PermN n → Fin n → PMF (Option D))
    (A : PermN n → (Fin n → Option D) → Prop) [∀ π o, Decidable (A π o)] :
    prob (runDist P) (fun r => A r.1 r.2.2) =
      ((Fintype.card (PermN n):ℝ)⁻¹) * ∑ π, ∑ o, (drawDist (P π) o).toReal * (if A π o then 1 else 0) := by
  classical
  rw [←average]
  simp [prob,SubmodGAPRandOrder.expect,mul_ite]
  apply sum_congr rfl
  intro i _
  by_cases hi : A i.1 i.2.2 <;> simp [hi]

private noncomputable def law {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (Q : Finset (Fin n)) (i : Fin n) :=
  (sub G Q).bind (fun x => selectOpt (fun j => x (i,j)))

private lemma col_bound {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p) (β : ℝ)
    (hs : IsMatchApproxSubroutine sub β) (Q : Finset (Fin n)) (v : Fin p) :
    ∑ i ∈ Q, (law G sub Q i (some v)).toReal ≤ 1 := by
  classical
  have he : ∑ i ∈ Q, law G sub Q i (some v) ≤ 1 := by
    simp only [law,PMF.bind_apply,←Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rw [←(sub G Q).tsum_coe]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x ∈ (sub G Q).support
    · have hf := (hs.2 G Q).1 x hx
      have hid (i : Fin n) : selectOpt (fun d => x (i,d)) (some v) = ENNReal.ofReal (x (i,v)) := by
        simp [selectOpt,show (∀ d,0 ≤ x (i,d)) ∧ ∑ d, x (i,d) ≤ 1 from ⟨fun d => hf.1 _,hf.2.2.1 i⟩]
      simp_rw [hid]
      rw [←mul_sum]
      apply mul_le_of_le_one_right' 
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hf.1 _),←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact (sum_le_univ_sum_of_nonneg (fun i => hf.1 (i,v))).trans (hf.2.2.2 v)
    · have hz : sub G Q x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [hz]
  simpa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _)] using ENNReal.toReal_mono ENNReal.one_ne_top he

private noncomputable def miss {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (v : Fin p) (π : PermN n) (k : ℕ) : ℝ :=
  if h : k < n then 1 - (law G sub (revealed π (k+1)) (π ⟨k,h⟩) (some v)).toReal else 1

private lemma miss_nn {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (v : Fin p) (π : PermN n) (k : ℕ) : 0 ≤ miss G sub v π k := by
  unfold miss
  split
  · apply sub_nonneg.mpr
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (law G sub (revealed π (k+1)) (π ⟨k,by assumption⟩)) (some v))
  · norm_num

private lemma surv {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p) (β : ℝ)
    (hs : IsMatchApproxSubroutine sub β) (v : Fin p) (L : ℕ) (hL : L ≤ n)
    (g : PermN n → ℝ) (hg : ∀ π, 0 ≤ g π)
    (hinv : ∀ π (k a : Fin n), k.val < L → a ≤ k → g (π * Equiv.swap k a) = g π)
    (t : ℕ) (ht : t ≤ L) :
    (∏ k ∈ Ico t L, (1 - 1/((k:ℝ)+1))) * (∑ π, g π) ≤
      ∑ π, g π * ∏ k ∈ Ico t L, miss G sub v π k := by
  classical
  induction ht using Nat.decreasingInduction with
  | self => simp
  | of_succ t ht ih =>
    let k : Fin n := ⟨t,by omega⟩
    let later (π : PermN n) := ∏ u ∈ Ico (t+1) L, miss G sub v π u
    let W (π : PermN n) := g π * later π
    have hW π : 0 ≤ W π := mul_nonneg (hg _) (prod_nonneg (fun _ _ => miss_nn ..))
    have hsym π (a : Fin n) (ha : a ≤ k) : W (π * Equiv.swap k a) = W π := by
      unfold W later
      rw [hinv _ _ _ ht ha]
      congr 1
      apply prod_congr rfl
      intro u hu
      have hu' := mem_Ico.mp hu
      have hh : u < n := by omega
      have hk' : k.val < u := by dsimp [k];omega
      have ha' : a.val < u := lt_of_le_of_lt ha hk'
      simp [miss,hh,swap_reveal π k a (u+1) (by omega) (by omega), Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (show (⟨u,hh⟩ : Fin n) ≠ k by intro e; have := congrArg Fin.val e; simp_all)
          (show (⟨u,hh⟩ : Fin n) ≠ a by intro e; have := congrArg Fin.val e; simp_all)]
    have hb := prefix_bound k W (fun Q i => (law G sub Q i (some v)).toReal) 1 hW hsym (col_bound G sub β hs · v)
    have hfactor : 0 ≤ (1 - 1/((t:ℝ)+1)) := by
      rw [sub_nonneg,div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hi := mul_le_mul_of_nonneg_left ih hfactor
    rw [←mul_assoc] at hi
    rw [prod_eq_prod_Ico_succ_bot ht]
    apply hi.trans
    change (1 - 1 / ((t:ℝ)+1)) * (∑ π, W π) ≤ _
    simp_rw [prod_eq_prod_Ico_succ_bot ht (miss G sub v _)]
    have rhs : (∑ π, g π * (miss G sub v π t * later π)) =
        (∑ π, W π) - ∑ π, W π * (law G sub (revealed π (t+1)) (π k) (some v)).toReal := by
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro π _
      simp only [miss, dif_pos (lt_of_lt_of_le ht hL),W,k]
      ring
    rw [rhs]
    change (∑ π, W π * (law G sub (revealed π (t+1)) (π k) (some v)).toReal) ≤
      1 / ((t:ℝ)+1) * ∑ π, W π at hb
    linarith

private lemma free_of_miss {n p : ℕ} (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p))
    (v : Fin p) (s : ℕ) (h : ∀ k : Fin n, t ≤ k.val → k.val < s → o k ≠ some v) :
    ∀ e ∈ alg3State t π o s, e.2 ≠ v := by
  induction s with
  | zero => simp [alg3State]
  | succ s ih =>
    have old := ih (fun k hk hk' => h k hk (by omega))
    rw [alg3State]
    split
    next hs =>
      unfold alg3Step
      split
      next j hj =>
        have hv : j ≠ v := by
          intro eq; subst j
          unfold tentAgent at hj
          split at hj
          next ht => exact h ⟨s,hs⟩ ht (Nat.lt_succ_self _) hj
          next => contradiction
        split
        · simpa [hv] using And.intro hv old
        · exact old
      next => exact old
    next => exact old

private lemma avoid_mass {D : Type} [Fintype D] [DecidableEq D] (P : PMF D) (v : D) :
    (∑ d, (P d).toReal * (if d = v then 0 else 1)) = 1 - (P v).toReal := by
  have h := sum_mass P
  rw [←sum_erase_add _ _ (mem_univ v)] at h
  rw [←sum_erase_add _ _ (mem_univ v)]
  simp only [if_true,mul_zero,add_zero]
  rw [←h,add_sub_cancel_right]
  apply sum_congr rfl
  intro i hi
  simp [(mem_erase.mp hi).1,sum_mass]

private lemma prefix_draws {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (t L : ℕ) (hL : L ≤ n) (v : Fin p) (π : PermN n) :
    (∑ o, (drawDist (matchDraw G sub t π) o).toReal *
      (if ∀ k : Fin n, t ≤ k.val → k.val < L → o k ≠ some v then 1 else 0)) =
      ∏ k ∈ Ico t L, miss G sub v π k := by
  classical
  let P := matchDraw G sub t π
  let F (k : Fin n) (d : Option (Fin p)) : ℝ :=
    if t ≤ k.val ∧ k.val < L ∧ d = some v then 0 else 1
  have ind (o : Fin n → Option (Fin p)) :
      (if ∀ k : Fin n, t ≤ k.val → k.val < L → o k ≠ some v then (1:ℝ) else 0) = ∏ k, F k (o k) := by
    split
    next h =>
      symm
      apply prod_eq_one
      intro k _
      simp [F, not_and.mpr (fun ht => not_and.mpr (fun hL => h k ht hL))]
    next h =>
      push Not at h
      obtain ⟨k,hk,hl,he⟩ := h
      exact (prod_eq_zero (mem_univ k) (by simp [F,hk,hl,he])).symm
  simp_rw [ind,draw_prod]
  have factor (k : Fin n) :
      (∑ d, ((P k) d).toReal * F k d) =
      if k.val ∈ Ico t L then miss G sub v π k.val else 1 := by
    by_cases hk : k.val ∈ Ico t L
    · obtain ⟨ht,hl⟩ := mem_Ico.mp hk
      simp only [F,ht,hl,true_and,if_pos hk,avoid_mass]
      simp [P,matchDraw,ht,miss,k.isLt,law]
    · have h := mt mem_Ico.mpr hk
      have hF d : F k d = 1 := if_neg (fun hc => h ⟨hc.1,hc.2.1⟩)
      simp only [hF,mul_one,sum_mass,if_neg hk]
  change (∏ k, ∑ d, ((P k) d).toReal * F k d) = _
  simp_rw [factor,←prod_filter]
  let R := univ.filter (fun k : Fin n => k.val ∈ Ico t L)
  have him : R.image Fin.val = Ico t L := by
    ext u
    simp only [R,mem_image,mem_filter,mem_univ,true_and,mem_Ico]
    constructor
    · rintro ⟨k,h,rfl⟩;exact h
    · rintro ⟨ht,hl⟩;exact ⟨⟨u,by omega⟩,⟨ht,hl⟩,rfl⟩
  change (∏ k ∈ R, miss G sub v π k.val) = _
  rw [←him,prod_image Fin.val_injective.injOn]



private abbrev leftPart {n : ℕ} (L : ℕ) := {i : Fin n // i.val < L}
private abbrev rightPart {n : ℕ} (L : ℕ) := {i : Fin n // ¬ i.val < L}
private noncomputable def suffixE {n : ℕ} {D : Type} [Fintype D] (L : ℕ) (P : Fin n → PMF (Option D))
    (g : (Fin n → Option D) → ℝ) :=
  ∑ b : rightPart (n:=n) L → Option D, (∏ i, (P i.val (b i)).toReal) *
      g (fun i => if h : i.val < L then none else b ⟨i,h⟩)

private lemma split_draw {n : ℕ} {D : Type} [Fintype D] (L : ℕ) (P : Fin n → PMF (Option D))
    (f g : (Fin n → Option D) → ℝ)
    (hf : ∀ o o', (∀ i : Fin n, i.val < L → o i = o' i) → f o = f o')
    (hg : ∀ o o', (∀ i : Fin n, L ≤ i.val → o i = o' i) → g o = g o') :
    (∑ o, (drawDist P o).toReal * (f o * g o)) =
      (∑ o, (drawDist P o).toReal * f o) * suffixE L P g := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i.val < L) (fun _ => Option D)
  let A := leftPart (n:=n) L → Option D
  let B := rightPart (n:=n) L → Option D
  let wa (a : A) := ∏ i, (P i.val (a i)).toReal
  let wb (b : B) := ∏ i, (P i.val (b i)).toReal
  let X (a : A) := f (fun i => if h : i.val < L then a ⟨i,h⟩ else none)
  let Y (b : B) := g (fun i => if h : i.val < L then none else b ⟨i,h⟩)
  have wf (a : A) (b : B) : (drawDist P (e.symm (a,b))).toReal = wa a * wb b := by
    simp only [drawDist,PMF.ofFintype_apply,ENNReal.toReal_prod]
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => i.val < L)]
    congr 1 <;> apply prod_congr rfl <;> intro i _ <;> simp [e,wa,wb,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]
  have xf (a : A) (b : B) : f (e.symm (a,b)) = X a := by
    apply hf;intro i hi;simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,hi]
  have yg (a : A) (b : B) : g (e.symm (a,b)) = Y b := by
    apply hg;intro i hi;simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,not_lt.mpr hi]
  have mass (i) : ∑ d, (P i d).toReal = 1 := by
    have h := (P i).tsum_coe
    rw [tsum_fintype] at h
    rw [←ENNReal.toReal_sum (fun d _ => (P i).apply_ne_top d),h,ENNReal.toReal_one]
  have total : ∑ b, wb b = 1 := by
    dsimp [wb]
    rw [←Fintype.prod_sum (fun (i : rightPart (n:=n) L) (d : Option D) => (P i.val d).toReal)]; simp only [mass,prod_const_one]
  change _ = _ * ∑ b, wb b * Y b
  rw [←Equiv.sum_comp e.symm (fun o => (drawDist P o).toReal * (f o*g o)),
      ←Equiv.sum_comp e.symm (fun o => (drawDist P o).toReal * f o)]
  simp only [Fintype.sum_prod_type,wf,xf,yg]
  have aux (a : A) : ∑ b, wa a * wb b * X a = wa a * X a := by
    simp_rw [mul_right_comm (wa a) _ (X a),←mul_sum,total,mul_one]
  change (∑ a : A, ∑ b : B, wa a * wb b * (X a * Y b)) = (∑ a : A, ∑ b : B, wa a * wb b * X a) * _
  simp_rw [aux]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private def noHit {n p : ℕ} (t L : ℕ) (o : Fin n → Option (Fin p)) (v : Fin p) : Prop :=
  ∀ k : Fin n, t ≤ k.val → k.val < L → o k ≠ some v

private lemma weighted_surv {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (β : ℝ) (hs : IsMatchApproxSubroutine sub β) (t L : ℕ) (ht : t ≤ L) (hL : L ≤ n)
    (v : Fin p) (F : PermN n → (Fin n → Option (Fin p)) → ℝ)
    (hF : ∀ π o, 0 ≤ F π o)
    (ho : ∀ π o o', (∀ i : Fin n, L ≤ i.val → o i = o' i) → F π o = F π o')
    (hp : ∀ π (k a : Fin n), k.val < L → a ≤ k → ∀ o, F (π * Equiv.swap k a) o = F π o) :
    (∏ i ∈ Ico t L, (1 - 1 / ((i:ℝ)+1))) *
      SubmodGAPRandOrder.expect (matchRunDist G sub t) (fun r => F r.1 r.2.2) ≤
      SubmodGAPRandOrder.expect (matchRunDist G sub t) (fun r =>
        if @decide (noHit t L r.2.2 v) (Classical.propDecidable _) then F r.1 r.2.2 else 0) := by
  classical
  let P := matchDraw G sub t
  let W π := suffixE L (P π) (F π)
  have hW π : 0 ≤ W π := sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg) (hF ..)
  have inv π (k a : Fin n) (hk : k.val < L) (ha : a ≤ k) : W (π * Equiv.swap k a) = W π := by
    unfold W suffixE
    apply sum_congr rfl
    intro b _
    rw [hp _ _ _ hk ha]
    congr 1
    apply prod_congr rfl
    intro i _
    have hi := i.property
    have ha' : a.val ≤ k.val := ha
    simp only [P,matchDraw,swap_reveal π k a (i.val.val+1) (by omega) (by omega),Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (show i.val ≠ k by intro e;rw [e] at hi;omega)
        (show i.val ≠ a by intro e;rw [e] at hi;omega)]
  have B := surv G sub β hs v L hL W hW inv t ht
  let hit (o : Fin n → Option (Fin p)) : ℝ := if noHit t L o v then 1 else 0
  have hm π : (∑ o, (drawDist (P π) o).toReal * hit o) = ∏ i ∈ Ico t L, miss G sub v π i :=
    by
      rw [←prefix_draws G sub t L hL v π]
      apply sum_congr rfl
      intro o _
      by_cases h : noHit t L o v <;> simp [hit,h,show (∀ i : Fin n, t ≤ i.val → i.val < L → o i ≠ some v) ↔ noHit t L o v from Iff.rfl,P]
  have hhit o o' (h : ∀ i : Fin n, i.val < L → o i = o' i) : hit o = hit o' := by
    have hiff : noHit t L o v ↔ noHit t L o' v :=
      ⟨fun H i ht hl => (h i hl) ▸ H i ht hl,fun H i ht hl => (h i hl).symm ▸ H i ht hl⟩
    simp [hit,hiff]
  have one π : (∑ o, (drawDist (P π) o).toReal * F π o) = W π := by
    simpa only [mul_one,one_mul,sum_mass] using split_draw L (P π) (fun _ => 1) (F π) (by simp) (ho π)
  have two π : (∑ o, (drawDist (P π) o).toReal * (if @decide (noHit t L o v) (Classical.propDecidable _) then F π o else 0)) =
      W π * ∏ i ∈ Ico t L, miss G sub v π i := by
    have h := split_draw L (P π) hit (F π) hhit (ho π)
    rw [hm] at h
    rw [mul_comm (W π)]
    convert h using 1
    apply sum_congr rfl
    intro o _
    by_cases hn : noHit t L o v <;> simp [hn,hit]
  unfold matchRunDist
  rw [average P F,average P (fun π o => if @decide (noHit t L o v) (Classical.propDecidable _) then F π o else 0)]
  change _ * (_ * ∑ π, ∑ o, (drawDist (P π) o).toReal * F π o) ≤ _ * _
  simp_rw [one,two]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left B (by positivity)

private noncomputable def safe {n p : ℕ} (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p))
    (k : Fin n) : Finset (Fin n × Fin p) := by
  classical
  exact match tentAgent t o k with
  | none => ∅
  | some v => if noHit t k.val o v then {(π k,v)} else ∅

private lemma safe_tent {n p : ℕ} (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p)) (k : Fin n) :
    safe t π o k ⊆ tentSet t π o k := by
  classical
  unfold safe tentSet
  cases tentAgent t o k <;> simp
  exact Classical.em _ |>.symm

private lemma safe_final {n p : ℕ} (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p)) (k : Fin n) :
    safe t π o k ⊆ alg3State t π o n := by
  classical
  have extend s : alg3State t π o s ⊆ alg3State t π o (s+1) := by
    rw [alg3State]
    split
    · unfold alg3Step
      split
      · split <;> simp
      · rfl
    · rfl
  have mono := monotone_nat_of_le_succ extend
  apply Subset.trans _ (mono (Nat.succ_le_of_lt k.isLt))
  rw [alg3State,dif_pos k.isLt]
  unfold safe alg3Step
  cases h : tentAgent t o k with
  | none => simp
  | some v =>
    by_cases hm : noHit t k.val o v
    · simp only [if_pos hm,if_pos (free_of_miss t π o v k.val hm)]
      simp
    · simp [hm]

private lemma marg_anti {E : Type} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : ForestRoundingNSW.Rounding.IsNMS f) (U S T : Finset E) (hst : S ⊆ T) :
    setMarginal f U T ≤ setMarginal f U S := by
  have h := hf.2.2 (U ∪ S) T
  rw [union_assoc,union_eq_right.mpr hst] at h
  have hm := hf.2.1 S ((U ∪ S) ∩ T) (fun e he => mem_inter.mpr ⟨mem_union_right _ he,hst he⟩)
  unfold setMarginal
  linarith

private def tailSet {n : ℕ} {E : Type} [DecidableEq E] (A : Fin n → Finset E) (s : ℕ) :=
  (univ.filter (fun k : Fin n => s ≤ k.val)).biUnion A

private lemma tail_step {n : ℕ} {E : Type} [DecidableEq E] (A : Fin n → Finset E)
    (s : ℕ) (hs : s < n) : tailSet A s = A ⟨s,hs⟩ ∪ tailSet A (s+1) := by
  unfold tailSet
  rw [show univ.filter (fun k : Fin n => s ≤ k.val) =
       insert ⟨s,hs⟩ (univ.filter (fun k : Fin n => s+1 ≤ k.val)) by
        ext k
        simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
        change s ≤ k.val ↔ k.val = s ∨ s+1 ≤ k.val
        omega, biUnion_insert]

private lemma gain_sum {n p : ℕ} (G : MatchingInstance n p) (t : ℕ) (π : PermN n)
    (o : Fin n → Option (Fin p)) :
    (∑ k : Fin n, setMarginal G.f (safe t π o k) (yAfter t π o (k.val+1))) ≤
       G.f (alg3State t π o n) := by
  classical
  let A := safe t π o
  let V s := G.f (tailSet A s)
  have h (k : Fin n) : setMarginal G.f (A k) (yAfter t π o (k.val+1)) ≤ V k.val - V (k.val+1) := by
    have hs : tailSet A (k.val+1) ⊆ yAfter t π o (k.val+1) := by
      apply biUnion_subset.mpr
      intro i hi e he
      exact mem_biUnion.mpr ⟨i,hi,safe_tent _ _ _ _ he⟩
    have hm := marg_anti G.f_nms (A k) _ _ hs
    simpa only [V,tail_step A k.val k.isLt,setMarginal] using hm
  have sumh := sum_le_sum (fun k (_ : k ∈ univ) => h k)
  apply sumh.trans
  rw [Fin.sum_univ_eq_sum_range (fun i => V i - V (i+1))]
  rw [sum_range_sub']
  have he : tailSet A n = ∅ := by
    simp [tailSet,show (univ.filter (fun k : Fin n => n ≤ k.val)) = ∅ from
      filter_eq_empty_iff.mpr (fun k _ => not_le.mpr k.isLt)]
  rw [show V n = 0 by change G.f (tailSet A n) = 0;rw [he];exact G.f_nms.1, sub_zero]
  apply G.f_nms.2.1
  exact biUnion_subset.mpr fun i _ => safe_final t π o i
private lemma after_congr {n p : ℕ} (t s : ℕ) (π π' : PermN n) (o o' : Fin n → Option (Fin p))
    (hp : ∀ i : Fin n, s ≤ i.val → π i = π' i)
    (ho : ∀ i : Fin n, s ≤ i.val → o i = o' i) : yAfter t π o s = yAfter t π' o' s := by
  apply biUnion_congr rfl
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [tentSet,tentAgent,ho i h,hp i h]

private noncomputable def gain {n p : ℕ} (G : MatchingInstance n p) (t : ℕ) (k : Fin n)
    (v : Fin p) (π : PermN n) (o : Fin n → Option (Fin p)) :=
  if o k = some v then setMarginal G.f {(π k,v)} (yAfter t π o (k.val+1)) else 0

private lemma step_bound {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (β : ℝ) (hs : IsMatchApproxSubroutine sub β) (t : ℕ) (k : Fin n) (ht : t ≤ k.val) :
    (∏ i ∈ Ico t k.val, (1 - 1/((i:ℝ)+1))) *
      SubmodGAPRandOrder.expect (matchRunDist G sub t) (fun r =>
        setMarginal G.f (tentSet t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))) ≤
      SubmodGAPRandOrder.expect (matchRunDist G sub t) (fun r =>
        setMarginal G.f (safe t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))) := by
  classical
  let P := matchRunDist G sub t
  let w := ∏ i ∈ Ico t k.val, (1 - 1/((i:ℝ)+1))
  let F := gain G t k
  let Y (π : PermN n) (o : Fin n → Option (Fin p)) := yAfter t π o (k.val+1)
  let Z (v : Fin p) (π : PermN n) (o : Fin n → Option (Fin p)) :=
    if noHit t k.val o v then F v π o else 0
  have B (v) : w * SubmodGAPRandOrder.expect P (fun r => F v r.1 r.2.2) ≤
      SubmodGAPRandOrder.expect P (fun r => Z v r.1 r.2.2) := by
    apply le_trans (weighted_surv G sub β hs t k.val ht k.isLt.le v (F v) ?_ ?_ ?_)
    · apply le_of_eq
      unfold SubmodGAPRandOrder.expect
      apply sum_congr rfl
      intro r _
      by_cases h : noHit t k.val r.2.2 v <;> simp [Z,h,P]
    · intro π o
      unfold F gain
      split
      · exact sub_nonneg.mpr (G.f_nms.2.1 _ _ subset_union_right)
      · rfl
    · intro π o o' h
      simp only [F,gain,h k le_rfl,after_congr t (k.val+1) π π o o' (fun _ _ => rfl) (fun i hi => h i (by omega))]
    · intro π a b ha hb o
      have hb' : b.val ≤ a.val := hb
      have fixed (i : Fin n) (hi : k.val ≤ i.val) : (π * Equiv.swap a b) i = π i := by
        rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne] <;> (intro e; subst i;omega)
      simp only [F,gain,fixed k le_rfl,after_congr t (k.val+1) _ π o o (fun i hi => fixed i (by omega)) (fun _ _ => rfl)]
  have fone (π : PermN n) (o : Fin n → Option (Fin p)) :
      ∑ v, F v π o = setMarginal G.f (tentSet t π o k) (Y π o) := by
    cases h : o k with
    | none => simp [F,gain,tentSet,tentAgent,ht,h,setMarginal,Y]
    | some v => simp [F,gain,tentSet,tentAgent,ht,h,Y]
  have zone (π : PermN n) (o : Fin n → Option (Fin p)) :
      ∑ v, Z v π o = setMarginal G.f (safe t π o k) (Y π o) := by
    cases h : o k with
    | none => simp [Z,F,gain,safe,tentAgent,ht,h,setMarginal,Y]
    | some v =>
      rw [sum_eq_single v]
      · by_cases hh : noHit t k.val o v <;> simp [Z,F,gain,safe,tentAgent,ht,h,hh,setMarginal,Y]
      · intro u _ hu
        simp [Z,F,gain,h,Ne.symm hu]
      · simp
  have inter (f : Fin p → PermN n → (Fin n → Option (Fin p)) → ℝ) :
      (∑ v, SubmodGAPRandOrder.expect P (fun r => f v r.1 r.2.2)) =
      SubmodGAPRandOrder.expect P (fun r => ∑ v, f v r.1 r.2.2) := by
    unfold SubmodGAPRandOrder.expect
    simp_rw [mul_sum]
    rw [sum_comm]
  have b := sum_le_sum (fun v (_ : v ∈ univ) => B v)
  simp only [←mul_sum, inter,fone,zone] at b
  exact b

private lemma product_ratio {t k : ℕ} (hp : 0 < t) (h : t ≤ k) :
    (∏ i ∈ Ico t k, (1-1/((i:ℝ)+1))) = (t:ℝ)/k := by
  induction k,h using Nat.le_induction with
  | base => simp [ne_of_gt hp]
  | succ k hk ih =>
    rw [prod_Ico_succ_top hk,ih,Nat.cast_add_one]
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
    ring

theorem solution {n p : ℕ} (G : MatchingInstance n p)
    (msub : MatchSubroutine n p) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hsub : IsMatchApproxSubroutine msub β) (t : ℕ) (ht : n ≤ 2*t) :
    (∑ ℓ ∈ Finset.Icc (t+1) n, (t:ℝ)/((ℓ:ℝ)-1) *
      expect (matchRunDist G msub t) (fun r =>
        setMarginal G.f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ))) ≤
      expect (matchRunDist G msub t) (fun r => G.f (alg3Out t r)) := by
  classical
  let P := matchRunDist G msub t
  let R := univ.filter (fun k : Fin n => t ≤ k.val)
  let T (k : Fin n) (r : Run n (Fin p)) := setMarginal G.f (tentSet t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))
  let A (k : Fin n) (r : Run n (Fin p)) := setMarginal G.f (safe t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))
  have h (k : Fin n) (hk : k ∈ R) : (t:ℝ)/k.val * SubmodGAPRandOrder.expect P (T k) ≤
      SubmodGAPRandOrder.expect P (A k) := by
    have htk := (mem_filter.mp hk).2
    have hp : 0 < t := by have := k.isLt; omega
    rw [←product_ratio hp htk]
    exact step_bound _ _ _ hsub _ _ htk
  have him : R.image (fun k : Fin n => k.val+1) = Icc (t+1) n := by
    ext u
    simp only [mem_image,R,mem_filter,mem_univ,true_and,mem_Icc]
    constructor
    · rintro ⟨k,h,rfl⟩;have := k.isLt;omega
    · rintro ⟨ht,hn⟩
      exact ⟨⟨u-1,by omega⟩,by change t ≤ u-1;omega,by simp;omega⟩
  rw [←him, sum_image (by intro a ha b hb e;apply Fin.ext;exact Nat.add_right_cancel e)]
  have hat (k : Fin n) (r : Run n (Fin p)) : yAt t r.1 r.2.2 (k.val+1) = tentSet t r.1 r.2.2 k := by
    simp [yAt,Nat.succ_le_of_lt k.isLt]
  simp only [Nat.cast_add_one,add_sub_cancel_right,hat]
  apply (sum_le_sum h).trans
  unfold SubmodGAPRandOrder.expect
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply le_trans _ (gain_sum G t r.1 r.2.2)
  exact sum_le_univ_sum_of_nonneg fun k =>
    sub_nonneg.mpr (G.f_nms.2.1 _ _ subset_union_right)
