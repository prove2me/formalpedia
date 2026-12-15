-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P60.transpose_criterion
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:46.837983+00:00
-- url     : https://prove2.me/submissions/66f35261-e745-4dc8-9c3d-6d7da7494ff9

import Definitions.hex_41.hex_28.Def_QAlgorithms_Papers_Independent_Information100_P60
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace JointHollow
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ
private def expect {n} (X : M n) (v : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (v i) * X i j * v j

private theorem phase (z : ℂ) : ∃ q : ℂ, ‖q‖=1 ∧ conj q*z+conj z*q=0 := by
  by_cases hz : z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  refine ⟨Complex.I*z/‖z‖,by simp [hz],?_⟩
  simp only [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

/-- Choose unit phases so the off-diagonal contribution cancels. -/
private theorem flat {n} (X : M n) (hx : X.IsHermitian) :
    ∃ v : Fin n → ℂ, (∀ i, ‖v i‖=1) ∧ expect X v = X.trace := by
  induction n with
  | zero => exact ⟨fun _ => 1,fun _ => by simp,by simp [expect,trace]⟩
  | succ n ih =>
    let Y := X.submatrix Fin.succ Fin.succ
    obtain ⟨v,hv,he⟩ := ih Y (hx.submatrix _)
    let z := ∑ j, X 0 j.succ*v j
    obtain ⟨q,hq,hz⟩ := phase z
    have cq : conj q*q=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hq]; norm_num
    have z' : ∑ i, conj (v i)*X i.succ 0=conj z := by
      simp only [z,map_sum,map_mul,show ∀ i : Fin n, conj (X 0 i.succ)=X i.succ 0 from fun i => hx.apply _ _]
      simp only [mul_comm]
    refine ⟨Fin.cons q v,fun i => Fin.cases hq hv i,?_⟩
    simp only [expect,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib,trace,diag_apply]
    change conj q*X 0 0*q + (∑ i,conj (v i)*X i.succ 0*q) +
      ((∑ j,conj q*X 0 j.succ*v j)+expect Y v)=X 0 0 + Y.trace
    rw [he,← Finset.sum_mul,z']
    have e : (∑ j : Fin n,conj q*X 0 j.succ*v j)=conj q*z := by simp [z,Finset.mul_sum,mul_assoc]
    rw [e]; linear_combination hz + X 0 0*cq

private theorem column {n} (v : Fin (n+1) → ℂ) (hv : ∀ i, ‖v i‖=1) :
    ∃ P : U (n+1), ∀ i, (P : M _) i 0 = v i / (Real.sqrt (n+1) : ℝ) := by
  let x : EuclideanSpace ℂ (Fin (n+1)) := WithLp.toLp 2 (fun i => v i / (Real.sqrt (n+1) : ℝ))
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hn' := Real.sq_sqrt hn.le
  have hnorm : ‖x‖=1 := by
    have e := PiLp.norm_sq_eq_of_L2 _ x
    change ‖x‖^2= ∑ i, ‖v i / (Real.sqrt (n+1) : ℝ)‖^2 at e
    simp [hv,hn',hn.ne'] at e
    rcases e with h | h <;> linarith [norm_nonneg x]
  let f : Fin (n+1) → EuclideanSpace ℂ (Fin (n+1)) := fun _ => x
  have ho : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict f) := by
    rw [orthonormal_subsingleton_iff]; exact fun _ => hnorm
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) ho
  refine ⟨⟨_,(EuclideanSpace.basisFun _ ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩,fun i => ?_⟩
  change b 0 i=_
  rw [hb 0 (by simp)]

/-- The matrix of an operator in the basis formed by the columns of P. -/
def pull {n} (P : U n) (X : M n) := (P : M n)ᴴ*X*(P : M n)
private theorem pull_trace {n} (P : U n) (X : M n) : (pull P X).trace=X.trace := by
  unfold pull; rw [trace_mul_cycle,show (P:M n)*(P:M n)ᴴ=1 from Unitary.coe_mul_star_self _,one_mul]
private theorem pull_herm {n} (P : U n) {X : M n} (hx : X.IsHermitian) : (pull P X).IsHermitian := by
  unfold pull; exact isHermitian_conjTranspose_mul_mul _ hx
private theorem pull_mul {n} (P Q : U n) (X : M n) : pull (P*Q) X=pull Q (pull P X) := by
  unfold pull; change ((P:M n)*(Q:M n))ᴴ*X*((P:M n)*(Q:M n))=_
  simp only [conjTranspose_mul,Matrix.mul_assoc]

private theorem first {n} (A B : M (n+1)) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ta : A.trace=0) (tb : B.trace=0) :
    ∃ P : U (n+1), pull P A 0 0=0 ∧ pull P B 0 0=0 := by
  let U₀ := ha.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin (n+1) → ℂ)
  have hD : pull U₀ A=D := by
    simpa only [Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star,U₀,pull,D,star_eq_conjTranspose,conjTranspose_conjTranspose] using ha.conjStarAlgAut_star_eigenvectorUnitary
  let C := pull U₀ B
  obtain ⟨v,hv,hb'⟩ := flat C (pull_herm _ hb)
  obtain ⟨P,hp⟩ := column v hv
  let s : ℂ := (Real.sqrt (n+1) : ℝ)
  have eval (X : M (n+1)) : pull P X 0 0 = expect X v / (s*s) := by
    simp only [pull,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,hp,map_div₀,
      Complex.conj_ofReal,Finset.sum_mul]
    unfold expect; rw [Finset.sum_comm]
    simp only [s,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hd : expect D v=D.trace := by
    have e (i) : conj (v i)*v i=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv]; norm_num
    simp [expect,D,diagonal_apply,trace,diag, mul_right_comm _ _ (v _),e]
  have td : D.trace=0 := hD ▸ (pull_trace U₀ A).trans ta
  have tc : C.trace=0 := (pull_trace U₀ B).trans tb
  exact ⟨U₀*P,by rw [pull_mul,hD,eval,hd,td,zero_div],by rw [pull_mul,show pull U₀ B=C from rfl,eval,hb',tc,zero_div]⟩

private def extend {n} (L : M n) : M (n+1) :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (L i))
private theorem extend_star {n} (L : M n) : (extend L)ᴴ=extend Lᴴ := by
  ext i j; change star (extend L j i) = extend Lᴴ i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [conjTranspose_apply,extend,Fin.cons_zero,Fin.cons_succ,star_one,star_zero]
private theorem extend_mul {n} (L K : M n) : extend L*extend K=extend (L*K) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> simp [extend,Matrix.mul_apply]
private theorem extend_one (n : ℕ) : extend (1:M n)=1 := by
  ext i j; refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [extend,one_apply,Ne.symm (Fin.succ_ne_zero _)]
private def liftU {n} (U₀ : U n) : U (n+1) :=
  ⟨extend (U₀:M n),by
    constructor
    · change (extend (U₀:M n))ᴴ*extend (U₀:M n)=1
      rw [extend_star,extend_mul,show (U₀:M n)ᴴ*(U₀:M n)=1 from Unitary.coe_star_mul_self _,extend_one]
    · change extend (U₀:M n)*(extend (U₀:M n))ᴴ=1
      rw [extend_star,extend_mul,show (U₀:M n)*(U₀:M n)ᴴ=1 from Unitary.coe_mul_star_self _,extend_one]⟩

private theorem lift_diag {n} (V : U n) (X : M (n+1)) (i : Fin (n+1)) :
    pull (liftU V) X i i = Fin.cons (α := fun _ => ℂ) (X 0 0) (fun j => pull V (X.submatrix Fin.succ Fin.succ) j j) i := by
  cases i using Fin.cases <;> simp only [pull,Matrix.mul_apply,conjTranspose_apply,Fin.sum_univ_succ,submatrix_apply] <;> simp [liftU,extend]

/-- Two traceless Hermitian matrices admit a common orthonormal basis in which
all diagonal entries of both matrices vanish. -/
theorem simultaneous_hollow {n} (A B : M n) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ta : A.trace=0) (tb : B.trace=0) :
    ∃ P : U n, (∀ i, pull P A i i=0) ∧ (∀ i, pull P B i i=0) := by
  induction n with
  | zero => exact ⟨1,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨P,ap,bp⟩ := first A B ha hb ta tb
    have tr (X : M (n+1)) (h₀ : pull P X 0 0=0) (ht : X.trace=0) :
        ((pull P X).submatrix Fin.succ Fin.succ).trace=0 := by
      have h := (pull_trace P X).trans ht
      simpa only [trace,diag,Fin.sum_univ_succ,h₀,zero_add,submatrix_apply] using h
    obtain ⟨Q,aq,bq⟩ := ih _ _ ((pull_herm P ha).submatrix _) ((pull_herm P hb).submatrix _) (tr A ap ta) (tr B bp tb)
    refine ⟨P*liftU Q,?_,?_⟩ <;> intro i <;> rw [pull_mul,lift_diag]
    · exact Fin.cases ap aq i
    · exact Fin.cases bp bq i

end JointHollow
end

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace JointHollow
theorem clock : ∃ V : unitaryGroup (Fin 3) ℂ, ∀ X : Matrix (Fin 3) (Fin 3) ℂ, (∀ i, X i i=0) →
    X+(V:Matrix _ _ ℂ)*X*(V:Matrix _ _ ℂ)ᴴ+(V:Matrix _ _ ℂ)ᴴ*X*(V:Matrix _ _ ℂ)=0 := by
  let w := Complex.exp (2*Real.pi*Complex.I/3)
  have hp : IsPrimitiveRoot w 3 := by simpa [w] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hu : w*conj w=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hp.norm'_eq_one (by decide)]; norm_num
  have hs : 1+w+w^2=0 := by simpa [Finset.sum_range_succ] using hp.geom_sum_eq_zero (by decide)
  have h2 : w*w=conj w := by
    linear_combination conj w*hp.pow_eq_one - w^2*hu
  have h2' : conj w*conj w=w := by simpa using congrArg (fun z : ℂ => conj z) h2
  let t : Fin 3 → ℂ := ![1,w,conj w]
  let D := diagonal t
  have du : Dᴴ*D=1 := by
    rw [show Dᴴ=diagonal (fun i => conj (t i)) from diagonal_conjTranspose _,diagonal_mul_diagonal]
    have h i : conj (t i)*t i=1 := by fin_cases i <;> simp [t,mul_comm,hu]
    ext i j; simp [diagonal_apply,h,one_apply]
  refine ⟨⟨D,du,mul_eq_one_comm.mp du⟩,fun X hx => ?_⟩
  change X+D*X*Dᴴ+Dᴴ*X*D=0
  have hsum : 1+w+conj w=0 := by simpa only [pow_two,h2] using hs
  have off (i j : Fin 3) (hij : i≠j) : 1 + t i*conj (t j)+conj (t i)*t j=0 := by
    fin_cases i <;> fin_cases j <;> simp_all [t,add_comm,add_left_comm,add_assoc]
  ext i j
  simp only [Matrix.add_apply,show Dᴴ=diagonal (fun i => conj (t i)) from diagonal_conjTranspose _,D,diagonal_mul,mul_diagonal,Matrix.zero_apply]
  by_cases e : i=j
  · subst j; simp [hx]
  · linear_combination X i j*off i j e
end JointHollow
end

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace JointHollow
private abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ
private abbrev rot (P : unitaryGroup (Fin 3) ℂ) := Unitary.conjStarAlgAut ℂ M₃ P

theorem joint_cancellation (A B : M₃) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace=0) (htB : B.trace=0) :
    ∃ W : unitaryGroup (Fin 3) ℂ, ∀ X ∈ ({A,B} : Set M₃),
    X+(W:M₃)*X*(W:M₃)ᴴ+(W:M₃)ᴴ*X*(W:M₃)=0 := by
  obtain ⟨P,pa,pb⟩ := simultaneous_hollow A B hA hB htA htB
  obtain ⟨V,hv⟩ := clock
  let W := P*V*P⁻¹
  refine ⟨W,fun X hx => ?_⟩
  let Y := (P:M₃)ᴴ*X*(P:M₃)
  have hy : ∀ i, Y i i=0 := by rcases hx with h | h <;> subst X <;> assumption
  have c : Y+rot V Y+rot V⁻¹ Y=0 := by
    change Y+_+(V:M₃)ᴴ*Y*((V:M₃)ᴴ)ᴴ=0
    rw [conjTranspose_conjTranspose]; exact hv Y hy
  have ey : Y=rot P⁻¹ X := by change _=(P:M₃)ᴴ*X*((P:M₃)ᴴ)ᴴ; rw [conjTranspose_conjTranspose]
  have z := congrArg (rot P) c
  change rot P (Y+rot V Y+rot V⁻¹ Y)=rot P 0 at z
  rw [ey] at z
  simp only [map_add,map_zero,← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel] at z
  have wi : P*(V⁻¹*P⁻¹)=W⁻¹ := by simp [W,mul_assoc]
  have wv : P*(V*P⁻¹)=W := (mul_assoc _ _ _).symm
  rw [wi,wv] at z
  have id : rot 1 X=X := by simp [rot]
  rw [id] at z
  change X+_+(W:M₃)ᴴ*X*(W:M₃)=0
  change X+_+(W:M₃)ᴴ*X*((W:M₃)ᴴ)ᴴ=0 at z
  simpa only [rot,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_conjTranspose] using z
end JointHollow
end


noncomputable section
open Matrix QAlgorithms.Papers.Independent.Information100.P60
open scoped Matrix ComplexConjugate
namespace QutritCriterion
local notation "M" => Mat (Fin 3)

private def word (A B : M) := (A^2*B^2*A*B).trace

private theorem chi_words (A B : M) : chi A B = word A B - word B A := trace_sub _ _

private theorem word_transpose (A B : M) : word Aᵀ Bᵀ = word B A := by
  unfold word
  rw [← trace_transpose (Aᵀ^2 * Bᵀ^2 * Aᵀ * Bᵀ)]
  simp only [transpose_mul,transpose_pow,transpose_transpose]
  calc
    _ = ((B*A)*(B^2*A^2)).trace := by rw [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

private theorem word_conj (U : unitaryGroup (Fin 3) ℂ) (A B : M) :
    word ((U:M)*A*(U:M)ᴴ) ((U:M)*B*(U:M)ᴴ) = word A B := by
  let F := Unitary.conjStarAlgAut ℂ M U
  change word (F A) (F B)=_
  unfold word
  rw [← map_pow,← map_pow,← map_mul,← map_mul,← map_mul]
  change ((U:M)*_*(U:M)ᴴ).trace=_
  rw [trace_mul_cycle,show (U:M)ᴴ*(U:M)=1 from Unitary.coe_star_mul_self _,one_mul]

theorem necessary (A B : M) (h : JointUET A B) : chi A B = 0 := by
  obtain ⟨U,ha,hb⟩ := h
  have e := word_conj U A B
  rw [ha,hb,word_transpose] at e
  exact (chi_words A B).trans (sub_eq_zero.mpr e.symm)

theorem diagonal_invariant (a : Fin 3 → ℂ) (B : M) :
    chi (diagonal a) B =
    (a 0-a 1)*(a 1-a 2)*(a 2-a 0)*
      (B 0 1*B 1 2*B 2 0-B 0 2*B 2 1*B 1 0) := by
  simp [chi,trace,diag,pow_two,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply]
  ring

private def ratio (z : ℂ) := if z=0 then 1 else conj z/z

private theorem ratio_unit (z : ℂ) : conj (ratio z)*ratio z=1 := by
  by_cases h : z=0
  · simp [ratio,h]
  · simp [ratio,h]

private theorem ratio_edge (z : ℂ) : ratio z*z=conj z := by
  by_cases h : z=0 <;> simp [ratio,h]

private theorem phases (x y z : ℂ) (hc : x*y*z=conj x*conj y*conj z) :
    ∃ a b c : ℂ, conj a*a=1 ∧ conj b*b=1 ∧ conj c*c=1 ∧
      a*x=conj x*b ∧ b*y=conj y*c ∧ c*z=conj z*a := by
  have unit (p q : ℂ) : conj (ratio p*ratio q)*(ratio p*ratio q)=1 := by
    simp only [map_mul,mul_mul_mul_comm _ _ (ratio p),ratio_unit,one_mul]
  by_cases hx : x=0
  · refine ⟨1,ratio y*ratio z,ratio z,by simp,unit _ _,ratio_unit _,by simp [hx],?_,by simp [ratio_edge]⟩
    rw [mul_right_comm,ratio_edge]
  by_cases hy : y=0
  · refine ⟨ratio x,1,ratio z*ratio x,ratio_unit _,by simp,unit _ _,by simp [ratio_edge],by simp [hy],?_⟩
    rw [mul_right_comm,ratio_edge]
  refine ⟨ratio x*ratio y,ratio y,1,unit _ _,ratio_unit _,by simp,?_,by simp [ratio_edge],?_⟩
  · rw [mul_right_comm,ratio_edge]
  · simp only [one_mul,ratio,if_neg hx,if_neg hy]
    field_simp
    linear_combination hc

theorem cycle_suffices (a : Fin 3 → ℂ) (B : M) (hb : B.IsHermitian)
    (hc : B 0 1*B 1 2*B 2 0=B 0 2*B 2 1*B 1 0) : JointUET (diagonal a) B := by
  have flip (i j : Fin 3) : conj (B i j)=B j i := hb.apply j i
  obtain ⟨u,v,w,hu,hv,hw,e,f,g⟩ := phases (B 0 1) (B 1 2) (B 2 0) (by simpa only [flip,mul_comm,mul_left_comm,mul_assoc] using hc)
  let t : Fin 3 → ℂ := ![u,v,w]
  have ht (i) : conj (t i)*t i=1 := by fin_cases i <;> assumption
  let D := diagonal t
  have dd : Dᴴ*D=1 := by
    rw [show Dᴴ=diagonal (fun i => conj (t i)) from diagonal_conjTranspose _,
        diagonal_mul_diagonal]; ext i j; simp [diagonal_apply,ht,Matrix.one_apply]
  have dd' : D*Dᴴ=1 := mul_eq_one_comm.mp dd
  refine ⟨⟨D,dd,dd'⟩,?_,?_⟩
  · change D*diagonal a*Dᴴ=(diagonal a)ᵀ
    rw [diagonal_transpose,show D*diagonal a=diagonal a*D by simp [D,diagonal_mul_diagonal,mul_comm],Matrix.mul_assoc,dd',mul_one]
  · change D*B*Dᴴ=Bᵀ
    suffices h : D*B=Bᵀ*D by rw [h,Matrix.mul_assoc,dd',mul_one]
    have rev (p q s : ℂ) (hp : conj p*p=1) (hq : conj q*q=1)
        (h : p*s=conj s*q) : q*conj s=s*p := by
      have h' := congrArg (fun a : ℂ => conj a) h
      simp only [map_mul,Complex.conj_conj] at h'
      linear_combination q*p*h' - q*conj s*hp + s*p*hq
    have e' := rev _ _ _ hu hv e
    have f' := rev _ _ _ hv hw f
    have g' := rev _ _ _ hw hu g
    simp only [flip] at e f g e' f' g'
    ext i j
    simp only [D,diagonal_mul,mul_diagonal,transpose_apply]
    fin_cases i <;> fin_cases j <;> first | assumption | exact mul_comm _ _

theorem diagonal_criterion (a : Fin 3 → ℂ) (B : M) (hb : B.IsHermitian)
    (ha : Function.Injective a) : JointUET (diagonal a) B ↔ chi (diagonal a) B=0 := by
  refine ⟨necessary _ _,fun h => cycle_suffices a B hb ?_⟩
  rw [diagonal_invariant,mul_eq_zero] at h
  have ne (i j : Fin 3) (hij : i≠j) : a i-a j≠0 := sub_ne_zero.mpr (ha.ne hij)
  exact sub_eq_zero.mp (h.resolve_left (mul_ne_zero (mul_ne_zero (ne _ _ (by decide)) (ne _ _ (by decide))) (ne _ _ (by decide))))

private abbrev act (U : unitaryGroup (Fin 3) ℂ) := Unitary.conjStarAlgAut ℂ M U

private theorem change_basis {A B : M} (U : unitaryGroup (Fin 3) ℂ) (h : JointUET A B) :
    JointUET (act U A) (act U B) := by
  obtain ⟨S,ha,hb⟩ := h
  let C := UnitaryGroup.map_star U
  refine ⟨C*S*U⁻¹,?_,?_⟩ <;>
    (apply (show ∀ X : M, act S X=Xᵀ → act (C*S*U⁻¹) (act U X)=(act U X)ᵀ from by
      intro X hx
      rw [← Unitary.conjStarAlgAut_mul_apply]
      simp only [inv_mul_cancel_right,Unitary.conjStarAlgAut_mul_apply,hx]
      change (U:M).map star * Xᵀ * ((U:M).map star)ᴴ = ((U:M)*X*(U:M)ᴴ)ᵀ
      rw [transpose_mul,transpose_mul,conjTranspose_transpose,Matrix.mul_assoc]
      congr 2
      ext i j; simp); assumption)

theorem simple_spectrum {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hs : Function.Injective ha.eigenvalues) : JointUET A B ↔ chi A B=0 := by
  refine ⟨necessary _ _,fun h => ?_⟩
  let U := ha.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ)
  let C := act U⁻¹ B
  have ad : act U D=A := ha.spectral_theorem.symm
  have bc : act U C=B := by
    unfold C act; rw [← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel]; simp
  have cz : chi D C=0 := by
    rw [← ad,← bc,chi_words] at h
    change word ((U:M)*D*(U:M)ᴴ) ((U:M)*C*(U:M)ᴴ) - word ((U:M)*C*(U:M)ᴴ) ((U:M)*D*(U:M)ᴴ)=0 at h
    rw [word_conj,word_conj] at h
    rwa [chi_words]
  have ch : C.IsHermitian := by
    change (act U⁻¹ B)ᴴ=act U⁻¹ B
    change star (act U⁻¹ B)=_
    rw [← map_star,show star B=B from hb.eq]
  have inj : Function.Injective (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ) :=
    Complex.ofReal_injective.comp hs
  rw [← ad,← bc]
  exact change_basis U ((diagonal_criterion _ C ch inj).2 cz)

private theorem two_values (f : Fin 3 → ℝ) (h : ¬Function.Injective f) :
    ∃ x y, ∀ i, f i=x ∨ f i=y := by
  by_cases e : f 0=f 1
  · exact ⟨f 0,f 2,fun i => by fin_cases i <;> simp_all⟩
  by_cases g : f 0=f 2
  · exact ⟨f 0,f 1,fun i => by fin_cases i <;> simp_all⟩
  by_cases j : f 1=f 2
  · exact ⟨f 0,f 1,fun i => by fin_cases i <;> simp_all⟩
  exact False.elim (h (by intro i j' eq; fin_cases i <;> fin_cases j' <;> simp_all))

private theorem quadratic {C : M} (hc : C.IsHermitian) (hs : ¬Function.Injective hc.eigenvalues) :
    ∃ s p : ℂ, C*C=s • C - p • (1:M) := by
  obtain ⟨x,y,hxy⟩ := two_values _ hs
  let f := (RCLike.ofReal ∘ hc.eigenvalues : Fin 3 → ℂ)
  let D := diagonal f
  let F := act hc.eigenvectorUnitary
  have eq : F D=C := hc.spectral_theorem.symm
  refine ⟨(x:ℂ)+y,(x:ℂ)*y,?_⟩
  have id : D*D=((x:ℂ)+y) • D-((x:ℂ)*y) • (1:M) := by
    rw [show D*D=diagonal (fun i => f i*f i) from diagonal_mul_diagonal _ _]
    ext i j
    by_cases hij : i=j
    · subst j; simp [D,f]
      rcases hxy i with h | h <;> rw [h] <;> ring
    · simp [D,hij]
  simpa only [map_mul,map_sub,map_smul,map_one,eq] using congrArg F id

private theorem degenerate_cycle {C : M} (hc : C.IsHermitian) (hs : ¬Function.Injective hc.eigenvalues) :
    C 0 1*C 1 2*C 2 0=C 0 2*C 2 1*C 1 0 := by
  obtain ⟨s,p,h⟩ := quadratic hc hs
  have e := congrArg (fun X : M => X 0 1) h
  have g := congrArg (fun X : M => X 1 0) h
  simp [Matrix.mul_apply,Fin.sum_univ_succ] at e g
  linear_combination C 0 1*g - C 1 0*e

theorem joint_iff {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    JointUET A B ↔ chi A B=0 := by
  refine ⟨necessary _ _,fun h => ?_⟩
  let U := ha.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ ha.eigenvalues : Fin 3 → ℂ)
  let C := act U⁻¹ B
  have ad : act U D=A := ha.spectral_theorem.symm
  have bc : act U C=B := by
    unfold C act; rw [← Unitary.conjStarAlgAut_mul_apply,mul_inv_cancel]; simp
  have ch : C.IsHermitian := by
    change star (act U⁻¹ B)=_
    rw [← map_star,show star B=B from hb.eq]
  rw [← ad,← bc]
  apply change_basis U
  by_cases hs : Function.Injective ch.eigenvalues
  · have dh : D.IsHermitian := isHermitian_diagonal_iff.mpr (fun i => by change conj (ha.eigenvalues i : ℂ) = _; simp)
    have cz : chi C D=0 := by
      rw [← ad,← bc,chi_words] at h
      change word ((U:M)*D*(U:M)ᴴ) ((U:M)*C*(U:M)ᴴ) - word ((U:M)*C*(U:M)ᴴ) ((U:M)*D*(U:M)ᴴ)=0 at h
      rw [word_conj,word_conj] at h
      exact (chi_words _ _).trans (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
    obtain ⟨S,hc,hd⟩ := (simple_spectrum ch dh hs).2 cz
    exact ⟨S,hd,hc⟩
  · exact cycle_suffices _ C ch (degenerate_cycle ch hs)

private theorem cancellation {A B : M} (h : JointUET A B)
    (hw : ∃ W : unitaryGroup (Fin 3) ℂ, ∀ X ∈ ({A,B} : Set M),
      X+(W:M)*X*(W:M)ᴴ+(W:M)ᴴ*X*(W:M)=0) : TransposeCancellation A B := by
  obtain ⟨S,ha,hb⟩ := h
  obtain ⟨W,hw⟩ := hw
  refine ⟨S*W,S*W⁻¹,fun X hx => ?_⟩
  have hX : act S X=Xᵀ := by rcases hx with he | he <;> first | exact he ▸ ha | exact he ▸ hb
  have z : X+act W X+act W⁻¹ X=0 := by
    change X+(W:M)*X*(W:M)ᴴ+(W:M)ᴴ*X*((W:M)ᴴ)ᴴ=0
    rw [conjTranspose_conjTranspose]; exact hw X hx
  have a := congrArg (act S) z
  change Xᵀ+act (S*W) X+act (S*W⁻¹) X=0
  simpa only [map_add,map_zero,← Unitary.conjStarAlgAut_mul_apply,hX] using a

end QutritCriterion
end

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/- This premise is the exact public signature of P60.joint_cancellation. -/
variable (joint_cancellation : ∀ (A B : Mat (Fin 3)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0),
    ∃ W : Matrix.unitaryGroup (Fin 3) ℂ, ∀ M ∈ ({A, B} : Set (Mat (Fin 3))),
      M + (W : Mat (Fin 3)) * M * (W : Mat (Fin 3))ᴴ + (W : Mat (Fin 3))ᴴ * M * (W : Mat (Fin 3)) = 0)

include joint_cancellation in
theorem transpose_criterion_of_joint_cancellation (A B : Mat (Fin 3)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0) :
    (JointUET A B ↔ chi A B = 0) ∧ (chi A B = 0 → TransposeCancellation A B) := by
  exact ⟨QutritCriterion.joint_iff hA hB, fun h => QutritCriterion.cancellation ((QutritCriterion.joint_iff hA hB).2 h) (joint_cancellation A B hA hB htA htB)⟩

end QAlgorithms.Papers.Independent.Information100.P60

end

#print axioms QutritCriterion.joint_iff
#print axioms QAlgorithms.Papers.Independent.Information100.P60.transpose_criterion_of_joint_cancellation

noncomputable section

open scoped Matrix ComplexConjugate ENNReal

open Filter Topology

namespace QAlgorithms.Papers.Independent.Information100.P60

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arxiv-2609.40355v1, PDF pp.21–22, Theorem 4, including the Eq.(67) consequence. -/
theorem _root_.solution (A B : Mat (Fin 3)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (htA : A.trace = 0) (htB : B.trace = 0) :
    (JointUET A B ↔ chi A B = 0) ∧ (chi A B = 0 → TransposeCancellation A B) := transpose_criterion_of_joint_cancellation JointHollow.joint_cancellation A B hA hB htA htB

end QAlgorithms.Papers.Independent.Information100.P60

end
