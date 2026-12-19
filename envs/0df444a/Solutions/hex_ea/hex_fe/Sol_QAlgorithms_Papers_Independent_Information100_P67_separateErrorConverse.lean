-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P67.separateErrorConverse
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T21:38:01.927921+00:00
-- url     : https://prove2.me/submissions/8fe721c7-3625-4ed8-8675-de3615f48a11

import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Information100.P67
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
namespace Sep
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I J A B E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
abbrev Mat (X : Type*) := Matrix X X ℂ
def frobeniusSq (X : Matrix J I ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)
lemma root (X : Mat I) (h : X.PosSemidef) :
    (cfc Real.sqrt X).PosSemidef ∧ cfc Real.sqrt X * cfc Real.sqrt X = X := by
  have he : CFC.sqrt X = cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt X h.nonneg,cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  rw [← he]
  exact ⟨nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    (CFC.sqrt_eq_iff _ _ h.nonneg (CFC.sqrt_nonneg _)).mp rfl⟩

lemma diagProd (U : Mat I) (hu : Uᴴ * U = 1) (f g : I → ℂ) :
    U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) =
      U * diagonal (fun i => f i * g i) * Uᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one,
      Matrix.mul_assoc U,diagonal_mul_diagonal]

lemma absolute (D : Mat I) (h : D.IsHermitian) :
    ∃ Z : Mat I, Z.trace.re = traceNorm D ∧ (Z-D).PosSemidef ∧ (Z+D).PosSemidef := by
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let Z := U * diagonal (fun i => ((|d i|:ℝ):ℂ)) * Uᴴ
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : D = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hz : Z.PosSemidef := (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr
    (abs_nonneg (d i)))).mul_mul_conjTranspose_same U
  have he : Z * Z = Dᴴ * D := by
    unfold Z
    rw [h.eq,hd,diagProd U hu,diagProd U hu]
    simp only [← Complex.ofReal_mul,abs_mul_abs_self]
  refine ⟨Z,?_,?_,?_⟩
  · have hr := CFC.sqrt_unique he hz.nonneg
    rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self D).nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)] at hr
    rw [traceNorm,hr]
  · unfold Z
    rw [hd,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    exact (show 0 ≤ ((|d i|:ℝ):ℂ) - (d i:ℂ) by
      rw [← Complex.ofReal_sub]; exact Complex.zero_le_real.mpr (sub_nonneg.mpr (le_abs_self _)))
  · unfold Z
    rw [hd,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro i
    exact (show 0 ≤ ((|d i|:ℝ):ℂ) + (d i:ℂ) by
      rw [← Complex.ofReal_add]; exact Complex.zero_le_real.mpr (by linarith [neg_le_abs (d i)]))

lemma frob (X : Mat I) : (frobeniusSq X:ℂ) = (Xᴴ * X).trace := by
  simp only [frobeniusSq,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,← starRingEnd_apply]
  rw [Finset.sum_comm]

lemma ps (A B D : Mat I) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) (he : D = (r:ℂ) • (A*A - B*B)) (Z : Mat I)
    (hm : (Z-D).PosSemidef) (hp : (Z+D).PosSemidef) :
    r * frobeniusSq (A-B) ≤ Z.trace.re := by
  have h := ha.isHermitian.sub hb.isHermitian
  let U : Mat I := h.eigenvectorUnitary
  let t := h.eigenvalues
  let T := diagonal (fun i => (t i:ℂ))
  let f := fun X : Mat I => Uᴴ * X * U
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have mul (X Y) : f (X*Y) = f X * f Y := by
    unfold f
    rw [← Matrix.mul_assoc _ (Uᴴ * Y) U,← Matrix.mul_assoc _ Uᴴ Y,
      Matrix.mul_assoc _ U Uᴴ,hv,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have tr (X) : (f X).trace = X.trace := by
    unfold f
    rw [trace_mul_cycle,hv,Matrix.one_mul]
  have lin (X Y) : f (X-Y) = f X - f Y := by simp [f,Matrix.mul_sub,Matrix.sub_mul]
  have eq : f (A-B) = T := by
    have hs : A-B = U*T*Uᴴ := by
      refine h.spectral_theorem.trans ?_
      rw [Unitary.conjStarAlgAut_apply]; rfl
    unfold f
    rw [hs,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  have hd' : f D = (r:ℂ) • (f A * T + T * f B) := by
    rw [he,show f ((r:ℂ) • (A*A - B*B)) = (r:ℂ) • f (A*A - B*B) by
      simp only [f,Matrix.mul_smul,Matrix.smul_mul],lin,mul,mul,← eq,lin,
      Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_cancel]
  have ht : frobeniusSq (A-B) = (T*T).trace.re := by
    rw [← Complex.ofReal_re (frobeniusSq _),frob,h.eq,← tr,mul,eq]
  rw [ht,← tr Z,Matrix.trace,Matrix.trace,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have pos (X : Mat I) (hx : X.PosSemidef) : 0 ≤ (f X i i).re :=
    (Complex.nonneg_iff.mp (show 0 ≤ f X i i from (hx.conjTranspose_mul_mul_same U).diag_nonneg)).1
  have u := pos _ hm
  have v := pos _ hp
  rw [lin,Matrix.sub_apply,Complex.sub_re] at u
  rw [show f (Z+D) = f Z + f D by simp [f,Matrix.mul_add,Matrix.add_mul],
    Matrix.add_apply,Complex.add_re] at v
  have z := congrArg (fun X : Mat I => (X i i).re) eq
  rw [lin] at z
  simp only [Matrix.sub_apply,Complex.sub_re,T,diagonal_apply_eq,Complex.ofReal_re] at z
  have dd : (f D i i).re = r * ((f A i i).re * t i + t i * (f B i i).re) := by
    rw [hd']
    simp [T,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [dd] at u v
  simp only [diag_apply,T,diagonal_mul_diagonal,diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re]
  rcases le_total 0 (t i) with hi|hi
  · nlinarith [mul_nonneg (mul_nonneg hr hi) (pos _ hb),congrArg (fun x => r * t i * x) z]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (pos _ ha)) hi,congrArg (fun x => r * t i * x) z]

lemma polar (W : Matrix J I ℂ) :
    ∃ D : Matrix I J ℂ, (D*W).PosSemidef ∧ (D*W)*(D*W) = Wᴴ*W ∧
      (Dᴴ*D)*(Dᴴ*D) = Dᴴ*D := by
  have p := posSemidef_conjTranspose_mul_self W
  let h := p.isHermitian
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let s := fun i => Real.sqrt (d i)
  let g := fun i => ((s i:ℂ)⁻¹)
  let R := U * diagonal g * Uᴴ
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : Wᴴ*W = U * diagonal (fun i => (d i:ℂ)) * Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hs (i : I) : (s i:ℂ) * (s i:ℂ) = (d i:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (p.eigenvalues_nonneg i)]
  have hr : Rᴴ = R := by
    have hg : (diagonal g)ᴴ = diagonal g := by
      ext i j
      by_cases e : i = j
      · subst j; simp [g]
      · simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
    unfold R
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hg,Matrix.mul_assoc]
  let D := R * Wᴴ
  have e : D*W = U * diagonal (fun i => (s i:ℂ)) * Uᴴ := by
    unfold D R
    rw [Matrix.mul_assoc _ Wᴴ,hd,diagProd U hu]
    have eg : (fun i => g i * (d i:ℂ)) = fun i => (s i:ℂ) := by
      funext i
      rw [← hs i]
      unfold g
      by_cases z : (s i:ℂ) = 0
      · simp [z]
      rw [← mul_assoc,inv_mul_cancel₀ z,one_mul]
    rw [eg]
  refine ⟨D,?_,?_,?_⟩
  · rw [e]
    exact (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (Real.sqrt_nonneg (d i)))).mul_mul_conjTranspose_same _
  · rw [e,diagProd U hu,hd,funext hs]
  · have q : R*R * (Wᴴ*W) * (R*R) = R*R := by
      unfold R
      rw [hd,diagProd U hu,diagProd U hu,diagProd U hu]
      have eg : (fun i => g i * g i * (d i:ℂ) * (g i * g i)) = fun i => g i * g i := by
        funext i
        rw [← hs i]
        unfold g
        by_cases z : (s i:ℂ) = 0
        · simp [z]
        field_simp
      rw [eg]
    have ed : Dᴴ*D = W*(R*R)*Wᴴ := by
      unfold D
      rw [conjTranspose_mul,conjTranspose_conjTranspose,hr]
      simp only [Matrix.mul_assoc]
    rw [ed]
    calc
      _ = W * (R*R * (Wᴴ*W) * (R*R)) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [q]


section
lemma trle (W Z : Mat I) (hz : Z.PosSemidef) (hw : Z*Z = Wᴴ*W) :
    W.trace.re ≤ Z.trace.re := by
  let h := hz.isHermitian
  let U : Mat I := h.eigenvectorUnitary
  let d := h.eigenvalues
  let T := diagonal (fun i => (d i:ℂ))
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hd : Z = U*T*Uᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]; rfl
  let X := Uᴴ * W * U
  have e : Xᴴ * X = T*T := by
    unfold X
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ U Uᴴ,hv,Matrix.mul_one,Matrix.mul_assoc Uᴴ Wᴴ,← hw,hd,diagProd U hu,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one,diagonal_mul_diagonal]
  have tx : X.trace = W.trace := by unfold X; rw [trace_mul_cycle,hv,Matrix.one_mul]
  have tz : Z.trace = T.trace := by rw [hd,trace_mul_cycle,hu,Matrix.one_mul]
  rw [← tx,tz,Matrix.trace,Matrix.trace,Complex.re_sum,Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have f := congrArg (fun M : Mat I => (M i i).re) e
  rw [show T*T = diagonal (fun j => (d j:ℂ) * (d j:ℂ)) from diagonal_mul_diagonal _ _] at f
  simp only [diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re,Matrix.mul_apply,
    conjTranspose_apply,← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self,Complex.re_sum] at f
  have g := Finset.single_le_sum (f := fun j => Complex.normSq (X j i))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  simp only [diag_apply,T,diagonal_apply_eq,Complex.ofReal_re]
  rw [Complex.normSq_apply] at g
  nlinarith [hz.eigenvalues_nonneg i, sq_nonneg (X i i).im]
lemma trpos {X : Mat I} (h : X.PosSemidef) : 0 ≤ X.trace.re := by
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1
lemma fid {X Y : Mat I} (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) :
    let S := cfc Real.sqrt X
    let T := cfc Real.sqrt Y
    (T*S).trace.re ≤ rootFidelity X Y ∧ rootFidelity X Y ≤ 1 := by
  intro S T
  obtain ⟨hs,hss⟩ := root X hx.1
  obtain ⟨ht,htt⟩ := root Y hy.1
  have s : Sᴴ = S := hs.isHermitian.eq
  have t : Tᴴ = T := ht.isHermitian.eq
  have a : S*S = X := hss
  have b : T*T = Y := htt
  obtain ⟨D,p,q,v⟩ := polar (T*S)
  have eq : rootFidelity X Y = (D*(T*S)).trace.re := by
    have u := CFC.sqrt_unique q p.nonneg
    rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self _).nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),conjTranspose_mul,s,t,← Matrix.mul_assoc,
      Matrix.mul_assoc S T T,b] at u
    exact congrArg (fun M : Mat I => M.trace.re) u
  rw [eq]
  refine ⟨trle _ _ p q,?_⟩
  have hp : (1 - Dᴴ*D).PosSemidef := by
    have u := posSemidef_conjTranspose_mul_self (1-Dᴴ*D)
    rwa [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,v,sub_self,sub_zero] at u
  have u := trpos (hp.conjTranspose_mul_mul_same T)
  rw [t,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,b,trace_sub,hy.2,Complex.sub_re,Complex.one_re] at u
  have w := trpos (posSemidef_conjTranspose_mul_self (D*T-S))
  have c : (T * Dᴴ * S).trace.re = (D*(T*S)).trace.re := by
    have e := congrArg Complex.re (trace_conjTranspose (S*(D*T)))
    rw [conjTranspose_mul,conjTranspose_mul,s,t] at e
    change (T * Dᴴ * S).trace.re = (S*(D*T)).trace.re at e
    rw [e,trace_mul_comm,Matrix.mul_assoc]
  rw [conjTranspose_sub,conjTranspose_mul,s,t,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    a,trace_sub,trace_sub,trace_sub,hx.2,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.one_re,
    c,trace_mul_comm S (D*T),Matrix.mul_assoc D T S] at w
  simp only [Matrix.mul_assoc] at w u
  linarith
lemma bound {X Y : Mat I} (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y)
    (Z : Mat I) (hm : (Z-(X-Y)).PosSemidef) (hp : (Z+(X-Y)).PosSemidef) :
    2 - 2 * rootFidelity X Y ≤ Z.trace.re := by
  let S := cfc Real.sqrt X
  let T := cfc Real.sqrt Y
  obtain ⟨hs,hss⟩ := root X hx.1
  obtain ⟨ht,htt⟩ := root Y hy.1
  have a := ps S T (X-Y) hs ht 1 zero_le_one (by rw [Complex.ofReal_one,one_smul,hss,htt]) Z hm hp
  have e := congrArg Complex.re (frob (S-T))
  rw [Complex.ofReal_re,conjTranspose_sub,hs.isHermitian.eq,ht.isHermitian.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hss,htt,trace_sub,trace_sub,trace_sub,
    hx.2,hy.2,trace_mul_comm S T,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.one_re] at e
  have g : (T*S).trace.re ≤ rootFidelity X Y := (fid hx hy).1
  linarith

end

section
def block (F : I → Mat J) : Mat (I × J) :=
  fun a b => if a.1 = b.1 then F a.1 a.2 b.2 else 0
lemma bp (F : I → Mat J) (p : ∀ i, (F i).PosSemidef) : (block F).PosSemidef := by
  let D (i : I) : Matrix (I × J) J ℂ := Matrix.of fun a j => if a.1 = i ∧ a.2 = j then 1 else 0
  have e : block F = ∑ i, D i * F i * (D i)ᴴ := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k
    · subst k; simp [block,D,Matrix.sum_apply,Matrix.mul_apply,ite_mul,mul_ite,ite_and]
    · simp [block,D,Matrix.sum_apply,Matrix.mul_apply,ite_mul,mul_ite,ite_and,h,Ne.symm h]
  rw [e]
  exact posSemidef_sum _ fun i _ => (p i).mul_mul_conjTranspose_same _
lemma bt (F : I → Mat J) : (block F).trace = ∑ i, (F i).trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,block]
def meas (P : Mat B) (R : Mat (B × E)) : Mat E :=
  fun e f => ∑ b, ∑ c, P c b * R (b,e) (c,f)
lemma mp (P : Mat B) (R : Mat (B × E)) (hp : P.PosSemidef) (hr : R.PosSemidef) :
    (meas P R).PosSemidef := by
  obtain ⟨hs,he⟩ := root P hp
  let S := cfc Real.sqrt P
  let D (i : B) : Matrix E (B × E) ℂ := Matrix.of fun e a => if e = a.2 then S i a.1 else 0
  have eq : meas P R = ∑ i, D i * R * (D i)ᴴ := by
    ext e f
    have hh : Sᴴ * S = P := by rw [hs.isHermitian.eq]; exact he
    simp only [meas,Matrix.sum_apply,Matrix.mul_apply,D,of_apply,conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite star,star_zero,zero_mul,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    conv_lhs => rw [← hh]
    simp only [Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b c =>
      ∑ i, star (S i c) * S i b * R (b,e) (c,f))]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]
  rw [eq]
  exact posSemidef_sum _ fun i _ => hr.mul_mul_conjTranspose_same _
lemma diagIso (U : Matrix (B × E) A ℂ) (h : IsIsometry U) (n : ℕ) :
    IsIsometry (dilationPower U n) := by
  ext a b
  let f := fun i : Fin n => fun j : B × E => star (U j (a i)) * U j (b i)
  have e : ∀ i, ∑ j, f i j = if a i = b i then 1 else 0 := by
    intro i
    change (Uᴴ*U) (a i) (b i) = _
    rw [show Uᴴ * U = 1 from h,one_apply]
  let g : ((Fin n → B) × (Fin n → E)) ≃ (Fin n → B × E) :=
    ⟨fun p i => (p.1 i,p.2 i),fun z => (fun i => (z i).1,fun i => (z i).2),fun _ => rfl,fun _ => rfl⟩
  simp only [Matrix.mul_apply,conjTranspose_apply,dilationPower,star_prod,← Finset.prod_mul_distrib]
  change (∑ x, ∏ i, f i (g x i)) = _
  rw [g.sum_comp (fun z => ∏ i, f i (z i)),← Fintype.prod_sum (κ := fun _ : Fin n => B × E) f]
  simp_rw [e]
  rw [one_apply]
  split
  · subst b; simp
  · rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
lemma mt (P : I → Mat B) (R : Mat (B × E)) (hp : ∑ i, P i = 1) :
    ∑ i, (meas (P i) R).trace = R.trace := by
  have l : ∑ i, meas (P i) R = meas (1 : Mat B) R := by
    ext e f
    conv_rhs => rw [← hp]
    simp only [Matrix.sum_apply,meas,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  rw [← trace_sum,l]
  simp [meas,Matrix.trace,Fintype.sum_prod_type,one_apply,ite_mul]
  rw [Finset.sum_comm]
lemma jp (U : Matrix (B × E) A ℂ) (h : IsIsometry U) {n : ℕ} (c : PrivateCode A B n)
    (hc : c.Valid) : IsDensityMatrix (jointOutput U c) := by
  let W := dilationPower U n
  let R := fun m => W * c.messages m * Wᴴ
  let F := fun m j => meas (c.measurement j) (R m)
  let z := (c.M : ℂ)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr (Nat.cast_nonneg _)
  have he : jointOutput U c = block (fun m => z • block (F m)) := rfl
  rw [he]
  constructor
  · apply bp
    intro m
    exact (bp _ (fun j => mp _ _ (hc.2.2.1 j)
      ((hc.2.1 m).1.mul_mul_conjTranspose_same W))).smul hz
  · have tr (m : Fin c.M) : (block (F m)).trace = 1 := by
      rw [bt,show (∑ j, (F m j).trace) = (R m).trace from mt c.measurement _ hc.2.2.2]
      unfold R
      rw [trace_mul_cycle,show Wᴴ*W = 1 from diagIso U h n,Matrix.one_mul,(hc.2.1 m).2]
    have hm : (c.M:ℂ) ≠ 0 := by exact_mod_cast hc.1.ne'
    simp [bt (fun m => z • block (F m)),trace_smul,tr,z,nsmul_eq_mul,hm]

end

section
def dropJ (X : Mat (I × I × E)) : Mat (I × E) :=
  fun a b => ∑ j, X (a.1,j,a.2) (b.1,j,b.2)
lemma dp {X : Mat (I × I × E)} (hx : X.PosSemidef) : (dropJ X).PosSemidef := by
  let f (j : I) (a : I × E) := (a.1,j,a.2)
  have e : dropJ X = ∑ j, X.submatrix (f j) (f j) := by ext; simp [dropJ,f,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun _ _ => hx.submatrix _
lemma dt (X : Mat (I × I × E)) : (dropJ X).trace = X.trace := by
  simp only [Matrix.trace,Fintype.sum_prod_type,diag_apply,dropJ]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
lemma left {X : Mat (I × E)} (hx : IsDensityMatrix X) : IsDensityMatrix (traceLeft X) := by
  constructor
  · have e : traceLeft X = ∑ k : I, X.submatrix (fun i => (k,i)) (fun i => (k,i)) := by
      ext; simp [traceLeft,Matrix.sum_apply]
    rw [e]
    exact posSemidef_sum _ fun _ _ => hx.1.submatrix _
  · rw [← hx.2]
    simp only [Matrix.trace,Fintype.sum_prod_type,diag_apply,traceLeft,of_apply]
    rw [Finset.sum_comm]
def ins (X : Mat (I × E)) : Mat (I × I × E) :=
  fun a b => if a.1 = a.2.1 ∧ b.1 = b.2.1 then X (a.1,a.2.2) (b.1,b.2.2) else 0
lemma ip {X : Mat (I × E)} (hx : X.PosSemidef) : (ins X).PosSemidef := by
  let D : Mat (I × I × E) := diagonal fun a => if a.1 = a.2.1 then 1 else 0
  let f (a : I × I × E) := (a.1,a.2.2)
  have e : ins X = D * X.submatrix f f * Dᴴ := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    by_cases a : i = j <;> by_cases b : l = m <;> simp [a,b,D,ins,f,diagonal_mul,mul_diagonal,ite_and,ite_mul,mul_ite]
  rw [e]
  exact (hx.submatrix _).mul_mul_conjTranspose_same _
lemma it (X : Mat (I × E)) : (ins X).trace = X.trace := by
  simp [Matrix.trace,Fintype.sum_prod_type,ins]
lemma ia (X Y : Mat (I × E)) : ins (X+Y) = ins X + ins Y := by
  ext i j; simp [ins]; split <;> simp
lemma isu (X Y : Mat (I × E)) : ins (X-Y) = ins X - ins Y := by
  ext i j; simp [ins]; split <;> simp
def tgt (M : ℕ) (S : Mat E) : Mat (Fin M × E) := block fun _ => (M:ℂ)⁻¹ • S
lemma idt (M : ℕ) (S : Mat E) : idealJoint M S = ins (tgt M S) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [ins,tgt,block,idealJoint,ite_and,and_assoc,Matrix.smul_apply]
lemma tp {M : ℕ} (hm : 0 < M) {S : Mat E} (hs : IsDensityMatrix S) :
    IsDensityMatrix (tgt M S) := by
  refine ⟨bp _ (fun _ => hs.1.smul (show 0 ≤ (M:ℂ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg _))),?_⟩
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [tgt,bt,trace_smul,hs.2,nsmul_eq_mul,hn]
lemma idealD {M : ℕ} (hm : 0 < M) {S : Mat E} (hs : IsDensityMatrix S) :
    IsDensityMatrix (idealJoint M S) := by
  rw [idt]; exact ⟨ip (tp hm hs).1,(it _).trans (tp hm hs).2⟩

def bad (X : Mat (I × I × E)) : Mat (I × I × E) :=
  fun a b => if a.1 = a.2.1 ∨ b.1 = b.2.1 then 0 else X a b
lemma badp {X : Mat (I × I × E)} (hx : X.PosSemidef) : (bad X).PosSemidef := by
  let D : Mat (I × I × E) := diagonal fun a => if a.1 = a.2.1 then 0 else 1
  have e : bad X = D * X * Dᴴ := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    by_cases a : i = j <;> by_cases b : l = m <;>
      simp [D,bad,diagonal_mul,mul_diagonal,a,b]
  rw [e]
  exact hx.mul_mul_conjTranspose_same _
variable (U : Matrix (B × E) A ℂ) {n : ℕ} (c : PrivateCode A B n)
lemma badt : (bad (jointOutput U c)).trace.re = decodingError U c := by
  simp only [Matrix.trace,Fintype.sum_prod_type,diag_apply,bad,or_self,Complex.re_sum,decodingError]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]
lemma splitX : jointOutput U c = bad (jointOutput U c) +
    ins (dropJ (jointOutput U c) - dropJ (bad (jointOutput U c))) := by
  ext ⟨i,j,e⟩ ⟨k,l,f⟩
  simp only [Matrix.add_apply,ins,Matrix.sub_apply,dropJ,← Finset.sum_sub_distrib]
  by_cases h : i = k
  · subst k
    by_cases a : i = j <;> by_cases b : i = l
    · subst j; subst l
      rw [if_pos ⟨rfl,rfl⟩,Finset.sum_eq_single i]
      · simp [bad]
      · intro m _ ne; simp [bad,Ne.symm ne]
      · simp
    · subst j; simp [bad,b,jointOutput,messageOutput]
    · subst l; simp [bad,a,Ne.symm a,jointOutput,messageOutput]
    · simp [bad,a,b]
  · simp [bad,h,jointOutput]

end

section
variable (U : Matrix (B × E) A ℂ) {n : ℕ} (c : PrivateCode A B n)
lemma converse (hu : IsIsometry U) (hc : c.Valid) :
    1 - (decodingError U c + secrecyError U c) ≤ rootFidelity (jointOutput U c)
      (idealJoint c.M (environmentMarginal U c)) := by
  let X := jointOutput U c
  let S := environmentMarginal U c
  let T := tgt c.M S
  let R := bad X
  let D := dropJ X - T
  have hx : IsDensityMatrix X := jp U hu c hc
  have hs : IsDensityMatrix S := left (left hx)
  have ht : IsDensityMatrix T := tp hc.1 hs
  have hr : R.PosSemidef := badp hx.1
  have hq := dp hr
  have hd : D.IsHermitian := (dp hx.1).isHermitian.sub ht.1.isHermitian
  obtain ⟨V,hv,hm,hp⟩ := absolute D hd
  let Z := R + ins (V + dropJ R)
  have e : X - idealJoint c.M S = R + ins (D - dropJ R) := by
    rw [idt]
    change X - ins T = _
    calc
      _ = (R + ins (dropJ X - dropJ R)) - ins T := congrArg (fun y => y - ins T) (splitX U c)
      _ = _ := by unfold D; rw [isu,isu,isu]; abel
  have l : (Z - (X - idealJoint c.M S)).PosSemidef := by
    rw [e,show Z - (R + ins (D - dropJ R)) = ins ((V-D)+dropJ R+dropJ R) by
      unfold Z; simp only [ia,isu]; abel]
    exact ip ((hm.add hq).add hq)
  have r : (Z + (X - idealJoint c.M S)).PosSemidef := by
    rw [e,show Z + (R + ins (D - dropJ R)) = (R+R) + ins (V+D) by
      unfold Z; simp only [ia,isu]; abel]
    exact (hr.add hr).add (ip hp)
  have g := bound hx (idealD hc.1 hs) Z l r
  have hz : Z.trace.re = decodingError U c + (traceNorm D + decodingError U c) := by
    unfold Z
    rw [trace_add,it,trace_add,dt,Complex.add_re,Complex.add_re,hv]
    rw [show R.trace.re = decodingError U c from badt U c]
  rw [hz] at g
  change 1 - (decodingError U c + 1/2 * traceNorm D) ≤ rootFidelity X (idealJoint c.M S)
  linarith
lemma opt (hu : IsIsometry U) (hc : c.Valid) :
    marginalFidelity U c ≤ optimizedFidelity U c := by
  have hx := jp U hu c hc
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨S,hS,rfl⟩
    have hi := idealD hc.1 hS
    have g := (fid hx hi).2
    have nn : 0 ≤ rootFidelity (jointOutput U c) (idealJoint c.M S) := by
      let W := cfc Real.sqrt (jointOutput U c)
      have p := hi.1.mul_mul_conjTranspose_same W
      rw [(root _ hx.1).1.isHermitian.eq] at p
      exact trpos (root _ p).1
    unfold squaredFidelity
    nlinarith
  · exact ⟨environmentMarginal U c,left (left hx),rfl⟩

end

end Sep
variable {A B E R S T X C Y G1 G2 : Type*}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

variable [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

variable [Fintype Y] [DecidableEq Y] [Fintype G1] [DecidableEq G1]

variable [Fintype G2] [DecidableEq G2]

theorem solution [Nonempty A] [Nonempty B] [Nonempty E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U)
    (q gap gamma : ℝ) (hgap : 0 < gap) (hgamma : 0 < gamma) (n0 : ℕ)
    (hdecay : OptimizedDecay U q gap gamma n0) :
    ∀ n ≥ n0, ∀ code : PrivateCode A B n, code.Valid →
      (n : ℝ) * (q + gap) ≤ Real.logb 2 code.M →
      1 - Real.rpow 2 (-gamma * n / 2) ≤ decodingError U code + secrecyError U code := by
  intro n hn c hc rate
  have h := (Sep.opt U c hU hc).trans (hdecay n hn c hc rate)
  unfold marginalFidelity squaredFidelity at h
  have he : (Real.rpow 2 (-gamma * n / 2)) ^ 2 = Real.rpow 2 (-gamma * n) := by
    change ((2:ℝ) ^ (-gamma * (n:ℝ) / 2)) ^ (2:ℕ) = (2:ℝ) ^ (-gamma * (n:ℝ))
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    <;> ring
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-gamma * n / 2)
  have hu : rootFidelity (jointOutput U c) (idealJoint c.M (environmentMarginal U c)) ≤
      Real.rpow 2 (-gamma * n / 2) := le_of_sq_le_sq (h.trans_eq he.symm) hp.le
  linarith [Sep.converse U c hU hc]

end
