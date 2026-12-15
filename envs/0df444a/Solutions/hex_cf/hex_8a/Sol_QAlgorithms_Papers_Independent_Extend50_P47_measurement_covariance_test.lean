-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.measurement_covariance_test
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:19.423823+00:00
-- url     : https://prove2.me/submissions/2e6fde66-eb54-4034-bacf-84c6bf443917

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PartialTraceFidelity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private theorem proj_le {P : Matrix I I ℂ} (hp : Pᴴ=P) (pp : P*P=P) : P≤1 := by
  apply Matrix.le_iff.mpr
  have pos := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hp,show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at pos

/-- Left polar factor for a rectangular matrix, including singular Gram matrices. -/
theorem left_factor (X : Matrix I J ℂ) :
    let R := CFC.sqrt (X*Xᴴ)
    ∃ W : Matrix I J ℂ, R*W=X ∧ X*Wᴴ=R ∧ W*Wᴴ≤1 ∧ Wᴴ*W≤1 := by
  intro R
  have rr : R*R=X*Xᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have H : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let d := H.eigenvalues
  let diag (f : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (f i:ℂ))
  let j i := (d i)⁻¹
  let p i : ℝ := if d i=0 then 0 else 1
  let L := T (diag j)
  let P := T (diag p)
  have spec : R=T (diag d) := H.spectral_theorem
  have mult (f g : I → ℝ) : T (diag f)*T (diag g)=T (diag (fun i => f i*g i)) := by
    rw [← map_mul]; simp [diag,diagonal_mul_diagonal]
  have herm (f : I → ℝ) : (T (diag f))ᴴ=T (diag f) := by
    change star (T (diag f))=_
    rw [← map_star]; simp [diag,Matrix.star_eq_conjTranspose]
  have rl : R*L=P := by
    rw [spec]; dsimp only [L,P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,j,h]
  have hl : Lᴴ=L := herm j
  have hp : Pᴴ=P := herm p
  have lr : L*R=P := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose rl
  have act (f : I → ℝ) (hf : ∀ i,d i=0 → f i=0) : P*T (diag f)=T (diag f) := by
    dsimp only [P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,h,hf]
  have pr : P*R=R := by rw [spec]; exact act d (fun _ h => h)
  have pl : P*L=L := act j (fun i hi => by simp [j,hi])
  have pp : P*P=P := act p (fun i hi => by simp [p,hi])
  let W := L*X
  have gram : W*Wᴴ=P := by
    dsimp [W]; rw [conjTranspose_mul,show Lᴴ=L from herm j]
    calc
      _ = L*(X*Xᴴ)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← rr,← Matrix.mul_assoc,lr,pr,rl]
  have px : P*X=X := by
    have h : (1-P)*(X*Xᴴ)=0 := by rw [← rr,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,pr,sub_self,Matrix.zero_mul]
    have h' := (mul_self_mul_conjTranspose_eq_zero X (1-P)).mp h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at h'
  have rwx : R*W=X := by change R*(L*X)=_; rw [← Matrix.mul_assoc,rl,px]
  have pw : P*W=W := by change P*(L*X)=_; rw [← Matrix.mul_assoc,pl]
  have rp : R*P=R := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose pr
  refine ⟨W,rwx,?_,by rw [gram]; exact proj_le hp pp,proj_le (by simp) ?_⟩
  · calc
      X*Wᴴ = R*(W*Wᴴ) := by rw [← Matrix.mul_assoc,rwx]
      _ = _ := by rw [gram,rp]
  · calc
      _ = Wᴴ*((W*Wᴴ)*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,pw]
private lemma trace_positive {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0≤(A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1

private lemma trace_bounded {A Z : Matrix I I ℂ} (h : A≤1) (hz : Z.PosSemidef) :
    (A*Z).trace.re ≤ Z.trace.re := by
  have hp := trace_positive (Matrix.le_iff.mp h) hz
  simpa [Matrix.sub_mul] using hp

private lemma trace_cross (W V : Matrix I J ℂ) (hw : W*Wᴴ≤1) (hv : V*Vᴴ≤1)
    {Z : Matrix I I ℂ} (hz : Z.PosSemidef) : (W*Vᴴ*Z).trace.re ≤ Z.trace.re := by
  have pos := trace_positive (posSemidef_self_mul_conjTranspose (W-V)) hz
  have eq : (V*Wᴴ*Z).trace.re = (W*Vᴴ*Z).trace.re := by
    have h := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (W*Vᴴ*Z)ᴴ = Z*V*Wᴴ by simp [hz.1.eq,Matrix.mul_assoc])
    simpa only [Matrix.trace_conjTranspose,RCLike.star_def,Complex.conj_re,
      trace_mul_comm Z (V*Wᴴ),Matrix.mul_assoc] using h.symm
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,eq] at pos
  linarith [trace_bounded hw hz,trace_bounded hv hz]

lemma root_eq {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B = (CFC.sqrt (CFC.sqrt A*B*CFC.sqrt A)).trace.re := by
  have h : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have pos := hb.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [h.eq] at pos
  unfold rootFidelity
  have hA : cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A ha.nonneg,cfcₙ_eq_cfc]
  rw [hA,CFC.sqrt_eq_real_sqrt _ pos.nonneg,cfcₙ_eq_cfc]

/-- Any common purification amplitudes give a lower bound on root fidelity. -/
theorem overlap_le_root (X Y : Matrix I J ℂ) :
    (X*Yᴴ).trace.re ≤ rootFidelity (X*Xᴴ) (Y*Yᴴ) := by
  let R := CFC.sqrt (X*Xᴴ)
  have hR : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let B := R*Y
  have gram : B*Bᴴ = R*(Y*Yᴴ)*R := by simp [B,conjTranspose_mul,hR.eq,Matrix.mul_assoc]
  obtain ⟨W,hX,_,hW,_⟩ := left_factor X
  obtain ⟨V,hY,_,hV,_⟩ := left_factor B
  let Z := CFC.sqrt (B*Bᴴ)
  have hZ : Z.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have adj : Bᴴ=Vᴴ*Z := by simpa only [conjTranspose_mul,show (CFC.sqrt (B*Bᴴ))ᴴ=Z from hZ.1.eq] using (congrArg Matrix.conjTranspose hY).symm
  have eq : (X*Yᴴ).trace=(W*Vᴴ*Z).trace := by
    calc
      _ = (R*W*Yᴴ).trace := by rw [show R*W=X from hX]
      _ = (W*(Yᴴ*R)).trace := by rw [Matrix.mul_assoc,trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = _ := by rw [show Yᴴ*R=Bᴴ by simp [B,hR.eq],adj,Matrix.mul_assoc]
  rw [root_eq (posSemidef_self_mul_conjTranspose X) (posSemidef_self_mul_conjTranspose Y),eq]
  change _ ≤ (CFC.sqrt (R*(Y*Yᴴ)*R)).trace.re
  rw [← gram]
  exact trace_cross W V hW hV hZ
/-- A pair of subnormalized amplitudes attains the fidelity, with the second
Gram matrix dominated by the specified second argument. -/
theorem overlap_witness {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix I I ℂ,X*Xᴴ=A ∧ Y*Yᴴ≤B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  let X := CFC.sqrt A
  let S := CFC.sqrt B
  have hx : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have xx : X*X=A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have ss : S*S=B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  let F := X*S
  obtain ⟨W,_,eq,_,bound⟩ := left_factor F
  refine ⟨X,S*Wᴴ,by rw [hx.eq,xx],?_,?_⟩
  · have h := (Matrix.le_iff.mp bound).mul_mul_conjTranspose_same S
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs.eq,ss,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  · have gg : F*Fᴴ=X*B*X := by simp only [F,conjTranspose_mul,hs.eq,hx.eq,Matrix.mul_assoc,← Matrix.mul_assoc S S,ss]
    have tr := congrArg (fun M : Matrix I I ℂ => M.trace.re) eq
    rw [root_eq ha hb]
    rw [gg] at tr
    have cc := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (F*Wᴴ)ᴴ=W*S*X by simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,hs.eq,Matrix.mul_assoc])
    simp only [trace_conjTranspose,RCLike.star_def,Complex.conj_re] at cc
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hs.eq]
    rw [trace_mul_comm X (W*S),← cc]
    exact tr

end PartialTraceFidelity
end
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
variable {G : Type*} [Fintype G] [Group G]
theorem group_projector (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g).val)
    Pᴴ=P ∧ P*P=P := by
  intro P
  let D : ℂ := Fintype.card G
  have nz : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mult (g h) : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
  have inv (g) : (U g).valᴴ=(U g⁻¹).val := by rw [map_inv]; rfl
  have fixed g : (U g).val*P=P := by
    change (U g).val*(D⁻¹ • ∑ h,(U h).val)=_
    rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [mult]
    exact congrArg (D⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  constructor
  · dsimp only [P,symmetryControlAverage]
    rw [conjTranspose_smul,conjTranspose_sum]; simp_rw [inv]
    have eq : (∑ x, (U x⁻¹).val) = ∑ x,(U x).val := Equiv.sum_comp (Equiv.inv G) (fun h => (U h).val)
    rw [eq]; simp
  · change (D⁻¹ • ∑ h,(U h).val)*P=P
    rw [Matrix.smul_mul,Matrix.sum_mul]; simp_rw [fixed]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp [D]

end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
local notation:max "M" A:arg => Matrix A A ℂ

theorem gram_rows {J : Type*} [Fintype J] (X Y : Matrix S J ℂ) :
    fromRows X Y * (fromRows X Y)ᴴ = fromBlocks (X*Xᴴ) (X*Yᴴ) (Y*Xᴴ) (Y*Yᴴ) := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]

theorem block_attain {A B : M S} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ T : M S,(fromBlocks A Tᴴ T B).PosSemidef ∧ T.trace.re=rootFidelity A B := by
  obtain ⟨X,Y,xx,yy,eq⟩ := PartialTraceFidelity.overlap_witness ha hb
  let C := CFC.sqrt (B-Y*Yᴴ)
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=B-Y*Yᴴ := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (Matrix.le_iff.mp yy).nonneg
  have first := posSemidef_self_mul_conjTranspose (fromRows X Y)
  have rest := posSemidef_self_mul_conjTranspose (fromRows (0:M S) C)
  rw [gram_rows,xx] at first
  rw [gram_rows,cc] at rest
  have pos := first.add rest
  simp only [conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,fromBlocks_add,add_zero,add_sub_cancel,add_sub_cancel_left] at pos
  refine ⟨Y*Xᴴ,?_,?_⟩
  · simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using pos
  · have e := congrArg (fun K : M S => K.trace.re) (conjTranspose_mul X Yᴴ)
    simp only [trace_conjTranspose,conjTranspose_conjTranspose,RCLike.star_def,Complex.conj_re] at e
    exact e.symm.trans eq

theorem feasible_state_projector {P : M S} (ph : Pᴴ=P) (pp : P*P=P) (hn : P≠0) :
    ∃ Y, Bose P Y := by
  have hp : P.PosSemidef := by simpa only [ph,pp] using posSemidef_self_mul_conjTranspose P
  have nz := mt hp.trace_eq_zero_iff.mp hn
  have tr := Complex.nonneg_iff.mp hp.trace_nonneg
  have realtr : (P.trace.re : ℂ)=P.trace := Complex.ext rfl tr.2
  have rne : P.trace.re ≠ 0 := by intro h; apply nz; rw [← realtr,h]; simp
  let X := P.trace.re⁻¹ • P
  have hx : IsDensityMatrix X := by
    refine ⟨hp.smul (inv_nonneg.mpr tr.1),?_⟩
    simp [X,Matrix.trace_smul,Complex.real_smul,realtr,nz]
  refine ⟨X,hx,?_⟩
  simp [X,Matrix.mul_smul,Matrix.smul_mul,pp]

end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace ProjectorOpt
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]
local notation:max "M" A:arg => Matrix A A ℂ
private lemma projected_bound (P : M S) (X Y : Matrix S J ℂ) (ph : Pᴴ=P) (pp : P*P=P)
    (supp : Y*Yᴴ=P*(Y*Yᴴ)*P) (ht : (Y*Yᴴ).trace=1) :
    (X*Yᴴ).trace.re^2 ≤ effectProb P (X*Xᴴ) := by
  let F := 1-P
  have fh : Fᴴ=F := by simp [F,ph]
  have fp : F*P=0 := by simp [F,Matrix.sub_mul,pp]
  have fy : F*Y=0 := Matrix.self_mul_conjTranspose_eq_zero.mp (by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Y Yᴴ,← Matrix.mul_assoc,supp,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,fp,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul])
  have py : P*Y=Y := by simpa [F,Matrix.sub_mul,sub_eq_zero,eq_comm] using fy
  have yp : Yᴴ*P=Yᴴ := by simpa only [conjTranspose_mul,ph] using congrArg Matrix.conjTranspose py
  let Z := P*X
  have zz : (Z*Zᴴ).trace.re=effectProb P (X*Xᴴ) := by
    dsimp [Z,effectProb]; rw [conjTranspose_mul,ph,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,pp]
    simp [Matrix.mul_assoc]
  have zy : (Z*Yᴴ).trace=(X*Yᴴ).trace := by
    dsimp [Z]; rw [trace_mul_cycle,yp,trace_mul_comm]
  let t := (X*Yᴴ).trace.re
  have yz : (Y*Zᴴ).trace.re=t := by
    have e := congrArg (fun K : M S => K.trace.re) (conjTranspose_mul Z Yᴴ)
    simp only [trace_conjTranspose,RCLike.star_def,Complex.conj_re,conjTranspose_conjTranspose,zy] at e
    exact e.symm
  have pos := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (Z-(t:ℂ) • Y)).trace_nonneg).1
  simp only [conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    ht,Complex.one_re,Complex.one_im,zero_mul,sub_zero,mul_zero,add_zero,zz,yz,zy] at pos
  change t^2 ≤ _
  dsimp only [t] at *
  nlinarith

private lemma upper {P A B : M S} (ph : Pᴴ=P) (pp : P*P=P) (ha : IsDensityMatrix A)
    (hb : Bose P B) : rootFidelity A B^2 ≤ effectProb P A := by
  obtain ⟨T,h,e⟩ := SymmetryResource.block_attain ha.1 hb.1.1
  let D := fromBlocks A Tᴴ T B
  let C := CFC.sqrt D
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=D := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ h.nonneg
  have eq := SymmetryResource.gram_rows C.toRows₁ C.toRows₂
  rw [fromRows_toRows,cc] at eq
  obtain ⟨hA,hT,_,hB⟩ := fromBlocks_inj.mp eq
  have b := projected_bound P C.toRows₁ C.toRows₂ ph pp (hB ▸ hb.2) (hB ▸ hb.1.2)
  simpa only [← hA,← hT,trace_conjTranspose,RCLike.star_def,Complex.conj_re,e] using b

theorem optimum {P A : M S} (ph : Pᴴ=P) (pp : P*P=P) (hn : P≠0) (ha : IsDensityMatrix A) :
    IsGreatest (symmetryFidelityValues A (Bose P)) (effectProb P A) := by
  have bound := fun B (h : Bose P B) => upper ph pp ha h
  refine ⟨?_,?_⟩
  · let p := effectProb P A
    obtain ⟨B,hB⟩ := SymmetryResource.feasible_state_projector ph pp hn
    have pos : 0 ≤ p := (sq_nonneg _).trans (bound B hB)
    by_cases hz : p=0
    · exact ⟨B,hB,le_antisymm (show p ≤ _ by rw [hz]; exact sq_nonneg _) (bound B hB)⟩
    let X := CFC.sqrt A
    let Z := P*X
    let c := (Real.sqrt p)⁻¹
    let Y := (c:ℂ) • Z
    have xx : X*Xᴴ=A := by
      rw [show Xᴴ=X from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq]
      exact CFC.sqrt_mul_sqrt_self _ ha.1.nonneg
    have zz : Z*Zᴴ=P*A*P := by simp only [Z,conjTranspose_mul,ph,Matrix.mul_assoc,← Matrix.mul_assoc X Xᴴ,xx]
    have tr : (Z*Zᴴ).trace.re=p := by rw [zz,trace_mul_cycle,pp]; rfl
    have trC : (Z*Zᴴ).trace=(p:ℂ) := by
      apply Complex.ext
      · exact tr
      · exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose Z).trace_nonneg).2.symm
    have hp := Real.sq_sqrt pos
    have sr := Real.sqrt_pos.2 (lt_of_le_of_ne pos (Ne.symm hz))
    have norm : c*(c*p)=1 := by dsimp [c]; field_simp; nlinarith
    have yy : Y*Yᴴ=(c:ℂ) • ((c:ℂ) • (Z*Zᴴ)) := by simp [Y,Matrix.smul_mul,Matrix.mul_smul]
    have py : P*Y=Y := by simp only [Y,Z,Matrix.mul_smul,← Matrix.mul_assoc,pp]
    have yp : Yᴴ*P=Yᴴ := by simpa only [conjTranspose_mul,ph] using congrArg Matrix.conjTranspose py
    have hs : Bose P (Y*Yᴴ) := by
      refine ⟨⟨posSemidef_self_mul_conjTranspose _,?_⟩,?_⟩
      · rw [yy,trace_smul,trace_smul,trC]; simp only [smul_eq_mul]; exact_mod_cast norm
      · rw [← Matrix.mul_assoc,py,Matrix.mul_assoc,yp]
    have xy : (X*Yᴴ).trace.re=c*p := by
      simp only [Y,Z,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.mul_smul,trace_smul,
        conjTranspose_mul,ph,← Matrix.mul_assoc,xx,trace_mul_comm A P,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; rfl
    have lo := PartialTraceFidelity.overlap_le_root X Y
    rw [xx,xy] at lo
    have cp : c*p=Real.sqrt p := by dsimp [c]; field_simp; nlinarith
    rw [cp] at lo
    exact ⟨_,hs,le_antisymm (by nlinarith) (bound _ hs)⟩
  · rintro _ ⟨B,hB,rfl⟩; exact bound B hB
end ProjectorOpt
end
noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {O : Type*} [Fintype O] [DecidableEq O]
private lemma density_le_one {O : Type*} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (hp.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have cap i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc

theorem compact_states : IsCompact {A : Matrix O O ℂ | IsDensityMatrix A} := by
  have closed : IsClosed {A : Matrix O O ℂ | IsDensityMatrix A} := by
    change IsClosed ({A : Matrix O O ℂ | A.PosSemidef} ∩ {A | A.trace=1})
    have pos : {A : Matrix O O ℂ | A.PosSemidef} = Set.Ici 0 := by
      ext; exact Matrix.nonneg_iff_posSemidef.symm
    rw [pos]
    exact isClosed_Ici.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  apply (isCompact_closedBall (0 : Matrix O O ℂ) 1).of_isClosed_subset closed
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1.nonneg).mpr (density_le_one hA.1 hA.2)

theorem fidelity_continuous {A : Matrix O O ℂ} (ha : A.PosSemidef) :
    ContinuousOn (fun B : Matrix O O ℂ => rootFidelity A B ^ 2) {B | IsDensityMatrix B} := by
  let R := cfc Real.sqrt A
  have rpos : 0≤R := by
    change 0 ≤ cfc Real.sqrt A
    rw [← cfcₙ_eq_cfc,← CFC.sqrt_eq_real_sqrt A ha.nonneg]
    exact CFC.sqrt_nonneg _
  have rh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp rpos).1
  have pos (B : Matrix O O ℂ) (hb : IsDensityMatrix B) : 0≤R*B*R := by
    simpa only [rh.eq] using (hb.1.mul_mul_conjTranspose_same R).nonneg
  have cont : ContinuousOn (fun B : Matrix O O ℂ => CFC.sqrt (R*B*R)) {B | IsDensityMatrix B} :=
    CFC.continuousOn_sqrt.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun B hB => pos B hB)
  have tr := continuous_id.matrix_trace.continuousOn.comp cont (Set.mapsTo_univ _ _)
  apply ((Complex.continuous_re.comp_continuousOn tr).pow 2).congr
  intro B hb
  unfold rootFidelity
  change (cfc Real.sqrt (R*B*R)).trace.re^2 = (CFC.sqrt (R*B*R)).trace.re^2
  rw [CFC.sqrt_eq_real_sqrt _ (pos B hb),cfcₙ_eq_cfc]

theorem partial_state {R S : Type*} [Fintype R] [Fintype S]
    {A : Matrix (R×S) (R×S) ℂ} (hA : IsDensityMatrix A) : IsDensityMatrix (traceLeft A) := by
  have eq : traceLeft A = ∑ i : R,A.submatrix (Prod.mk i) (Prod.mk i) := by
    ext k l; simp [traceLeft,Matrix.sum_apply]
  refine ⟨eq ▸ posSemidef_sum _ (fun i _ => hA.1.submatrix _),?_⟩
  change (∑ k, ∑ j, A (j,k) (j,k)) = 1
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : R × S => A z z)]
  exact hA.2

end SymmetryResource
end
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {G R S R' S' : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
  [Fintype R'] [Fintype S'] [DecidableEq R'] [DecidableEq S']
  [Nonempty R] [Nonempty S] [Nonempty R'] [Nonempty S']
local notation:max "M" A:arg => Matrix A A ℂ
private theorem compact_ext {Q : M (R×S) → Prop} (hq : IsCompact {X | Q X})
    (hd : ∀ X,Q X → IsDensityMatrix X) : IsCompact {Y | Extension Q Y} := by
  have eq : {Y | Extension Q Y} = traceLeft '' {X | Q X} := by
    ext Y; constructor
    · exact fun ⟨_,h⟩ => h
    · rintro ⟨X,hX,rfl⟩
      exact ⟨partial_state (hd X hX),X,hX,rfl⟩
  rw [eq]
  apply hq.image
  apply continuous_matrix; intro i j
  change Continuous (fun X : M (R×S) => ∑ k,X (k,i) (k,j))
  exact continuous_finsetSum _ (fun k _ => continuous_apply_apply _ _)

theorem compact_se (U : G → M (R×S)) : IsCompact {Y | SE U Y} := by
  apply compact_ext (hd := fun _ h => h.1)
  have eq : {X | Sym U X} = {X : M (R×S) | IsDensityMatrix X} ∩ ⋂ g, {X | X=U g*X*(U g)ᴴ} := by
    ext; simp [QAlgorithms.Papers.Independent.Extend50.P47.Sym]
  rw [eq]; apply compact_states.inter_right
  exact isClosed_iInter fun g => isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const)

theorem compact_bse [Fintype G] (U : G → M (R×S)) : IsCompact {Y | BSE U Y} := by
  apply compact_ext (hd := fun _ h => h.1)
  let P := symmetryControlAverage U
  change IsCompact ({X | IsDensityMatrix X} ∩ {X | X=P*X*P})
  exact compact_states.inter_right (isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const))

theorem se_exists (U : G → Matrix.unitaryGroup (R×S) ℂ) :
    ∃ σ, SE (fun g => (U g).val) σ := by
  let d : ℝ := Fintype.card (R×S)
  let X : M (R×S) := (d⁻¹:ℝ) • 1
  have dx : IsDensityMatrix X := by
    have dp : 0<d := by dsimp [d]; positivity
    refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr dp.le),?_⟩
    simp [X,Matrix.trace_smul,d,Complex.real_smul,smul_eq_mul] <;> field_simp
  refine ⟨traceLeft X,partial_state dx,X,⟨dx,?_⟩,rfl⟩
  intro g
  simp [X,Matrix.mul_smul,Matrix.smul_mul,show (U g).val*(U g).valᴴ=1 from Unitary.coe_mul_star_self _]

theorem greatest {X : Type*} [Fintype X] [DecidableEq X] (A : M X) (ha : IsDensityMatrix A)
    (Q : M X → Prop) (compact : IsCompact {Y | Q Y}) (ne : ∃ Y,Q Y) (dens : ∀ Y,Q Y → IsDensityMatrix Y) :
    ∃ Y, Q Y ∧ IsGreatest (symmetryFidelityValues A Q) (rootFidelity A Y^2) := by
  obtain ⟨Y,hY,hmax⟩ := compact.exists_isMaxOn ne ((fidelity_continuous ha.1).mono (fun Y h => dens Y h))
  refine ⟨Y,hY,⟨⟨Y,hY,rfl⟩,?_⟩⟩
  rintro v ⟨Z,hZ,rfl⟩
  exact hmax hZ

end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace PurifierChannel
variable {P S T J K : Type*} [Fintype P] [Fintype S] [Fintype T] [Fintype J] [Fintype K]
  [DecidableEq P] [DecidableEq S] [DecidableEq T] [DecidableEq J] [DecidableEq K]
local notation:max "M" A:arg => Matrix A A ℂ
theorem align (X : Matrix S P ℂ) (Y : Matrix S J ℂ) (g : X*Xᴴ=Y*Yᴴ) :
    ∃ D : Matrix P J ℂ, ∃ H : M P, X*D=Y ∧ X*H=0 ∧ D*Dᴴ+H*Hᴴ=1 := by
  obtain ⟨U,_,xu,_,uu⟩ := PartialTraceFidelity.left_factor X
  obtain ⟨V,rv,_,vv,_⟩ := PartialTraceFidelity.left_factor Y
  let D := Uᴴ*V
  have xd : X*D=Y := by dsimp [D]; rw [← Matrix.mul_assoc,xu,g,rv]
  have le : D*Dᴴ≤1 := by
    apply le_trans _ uu; apply Matrix.le_iff.mpr
    have p := (Matrix.le_iff.mp vv).mul_mul_conjTranspose_same Uᴴ
    simpa only [D,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul] using p
  let H := CFC.sqrt (1-D*Dᴴ)
  have hh : Hᴴ=H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have hs : H*Hᴴ=1-D*Dᴴ := by rw [hh]; exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr le)
  refine ⟨D,H,xd,Matrix.self_mul_conjTranspose_eq_zero.mp ?_,by rw [hs]; abel⟩
  calc (X*H)*(X*H)ᴴ = X*(H*Hᴴ)*Xᴴ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
       _ = X*Xᴴ-(X*D)*(X*D)ᴴ := by rw [hs]; simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
       _ = 0 := by rw [xd,g,sub_self]

def amplitude (v : EuclideanSpace ℂ (P×S)) : Matrix S P ℂ := fun s p => v (p,s)
def flatten (C : Matrix (T×S) J ℂ) : Matrix S (T×J) ℂ := fun s u => C (u.1,s) u.2
theorem flatten_gram (C : Matrix (T×S) J ℂ) :
    flatten C*(flatten C)ᴴ=traceLeft (C*Cᴴ) := by
  ext; simp [flatten,traceLeft,mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
theorem input_gram (v : EuclideanSpace ℂ (P×S)) :
    amplitude v*(amplitude v)ᴴ=traceLeft (pureDensity v) := by
  ext; simp [amplitude,traceLeft,pureDensity,mul_apply,conjTranspose_apply,Complex.star_def]

theorem apply_pure (F : K → Matrix T P ℂ) (v : EuclideanSpace ℂ (P×S)) (a b : T×S) :
    firstChannel (krausApply F) (pureDensity v) a b =
      ∑ k,(amplitude v*(F k)ᵀ) a.2 a.1 * conj ((amplitude v*(F k)ᵀ) b.2 b.1) := by
  let u (s : S) : P → ℂ := fun p => v (p,s)
  change (∑ k, F k * Matrix.vecMulVec (u a.2) (star (u b.2)) * (F k)ᴴ) a.1 b.1=_
  rw [Matrix.sum_apply]; apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  simp [Matrix.vecMulVec,Matrix.vecMul,Matrix.mulVec,dotProduct,amplitude,u,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]

/-- A local channel on the purifying register realizes every positive extension
with the same retained marginal. No full-rank assumption is needed. -/
theorem realize [Nonempty T] (v : EuclideanSpace ℂ (P×S)) (W : M (T×S)) (hw : W.PosSemidef)
    (hm : traceLeft (pureDensity v)=traceLeft W) :
    ∃ N : Superop P T, IsChannel N ∧ firstChannel N (pureDensity v)=W := by
  classical
  let C := CFC.sqrt W
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=W := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hw.nonneg
  let X := amplitude v
  have g : X*Xᴴ=flatten C*(flatten C)ᴴ := by rw [flatten_gram,cc,← hm,input_gram]
  obtain ⟨D,H,xd,xh,complete⟩ := align X (flatten C) g
  let t0 : T := Classical.choice inferInstance
  let F : ((T×S) ⊕ P) → Matrix T P ℂ := Sum.elim
    (fun k t p => D p (t,k)) (fun k t p => if t=t0 then H p k else 0)
  have fl (k : T×S) (t : T) (p : P) : F (.inl k) t p=D p (t,k) := rfl
  have fr (k : P) (t : T) (p : P) : F (.inr k) t p=(if t=t0 then H p k else 0) := rfl
  have good (k : T×S) (s : S) (t : T) : (X*(F (.inl k))ᵀ) s t=C (t,s) k :=
    congrFun (congrFun xd s) (t,k)
  have bad (k : P) (s : S) (t : T) : (X*(F (.inr k))ᵀ) s t=0 := by
    by_cases h : t=t0
    · simpa [Matrix.mul_apply,fr,h] using congrFun (congrFun xh s) k
    · simp [Matrix.mul_apply,fr,h]
  have tp : IsKrausFamily F := by
    ext i j
    have e := congrFun (congrFun complete j) i
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at e
    change (∑ k,(F k)ᴴ*F k) i j=_
    rw [Matrix.sum_apply,Fintype.sum_sum_type]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,fl,fr]
    simp [apply_ite,ite_mul,mul_ite,Finset.sum_ite_irrel]
    rw [Finset.sum_comm]
    simpa only [Fintype.sum_prod_type,mul_comm,Matrix.one_apply,eq_comm,Complex.star_def] using e
  let e := (Fintype.equivFin ((T×S) ⊕ P)).symm
  refine ⟨krausApply F,⟨_,fun i => F (e i),?_,?_⟩,?_⟩
  · unfold IsKrausFamily; rw [Equiv.sum_comp e (fun k => (F k)ᴴ*F k)]; exact tp
  · intro Z; unfold krausApply; exact (Equiv.sum_comp e (fun k => F k*Z*(F k)ᴴ)).symm
  · ext a b
    rw [apply_pure,Fintype.sum_sum_type]
    change (∑ k,(X*(F (.inl k))ᵀ) _ _ * conj ((X*(F (.inl k))ᵀ) _ _))+
      (∑ k,(X*(F (.inr k))ᵀ) _ _ * conj ((X*(F (.inr k))ᵀ) _ _))=_
    simp only [good,bad,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    exact congrFun (congrFun cc a) b
theorem retained {N : Superop P T} (hn : IsChannel N) (Y : M (P×S)) :
    traceLeft (firstChannel N Y)=traceLeft Y := by
  obtain ⟨k,F,hf,he⟩ := hn
  have tp (Z : M P) : (N Z).trace=Z.trace := by
    rw [he]; unfold krausApply; rw [trace_sum]
    simp_rw [trace_mul_cycle (F _) Z _]
    rw [← trace_sum,← Matrix.sum_mul,show ∑ j,(F j)ᴴ*F j=1 from hf,Matrix.one_mul]
  ext s t; exact tp (Matrix.of (fun a b => Y (a,s) (b,t)))

theorem positive {N : Superop P T} (hn : IsChannel N) (v : EuclideanSpace ℂ (P×S)) :
    (firstChannel N (pureDensity v)).PosSemidef := by
  obtain ⟨k,F,hf,he⟩ := hn
  let Z : Matrix (T×S) (Fin k) ℂ := fun a j => (amplitude v*(F j)ᵀ) a.2 a.1
  have e : firstChannel N (pureDensity v)=Z*Zᴴ := by
    rw [show N=krausApply F from funext he]; ext a b; exact apply_pure F v a b
  rw [e]; exact posSemidef_self_mul_conjTranspose _

theorem reachable [Nonempty T] (v : EuclideanSpace ℂ (P×S)) (W : M (T×S)) :
    (∃ N : Superop P T, IsChannel N ∧ firstChannel N (pureDensity v)=W) ↔
      W.PosSemidef ∧ traceLeft W=traceLeft (pureDensity v) := by
  constructor
  · rintro ⟨N,hn,rfl⟩; exact ⟨positive hn v,retained hn _⟩
  · rintro ⟨hp,hm⟩; exact realize v W hp hm.symm

end PurifierChannel
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47 PurifierChannel
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace ExtensionFidelity
variable {S T J P G : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype J]
  [Fintype P] [DecidableEq P]
local notation:max "M" A:arg => Matrix A A ℂ
private theorem witnesses {A B : M S} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix S (S⊕S) ℂ,X*Xᴴ=A ∧ Y*Yᴴ=B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  obtain ⟨T,hd,he⟩ := SymmetryResource.block_attain ha hb
  let C := CFC.sqrt (fromBlocks A Tᴴ T B)
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=fromBlocks A Tᴴ T B := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hd.nonneg
  have eq := SymmetryResource.gram_rows C.toRows₁ C.toRows₂
  rw [fromRows_toRows,cc] at eq
  obtain ⟨xx,xy,_,yy⟩ := fromBlocks_inj.mp eq
  refine ⟨_,_,xx.symm,yy.symm,?_⟩
  simpa only [← xy,trace_conjTranspose,RCLike.star_def,Complex.conj_re] using he

private theorem cross (C D : Matrix (T×S) J ℂ) :
    (flatten C*(flatten D)ᴴ).trace=(C*Dᴴ).trace := by
  simp only [trace,diag,flatten,mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem marginal_bound {A B : M (T×S)} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B ≤ rootFidelity (traceLeft A) (traceLeft B) := by
  obtain ⟨X,Y,xx,yy,xy⟩ := witnesses ha hb
  have h := PartialTraceFidelity.overlap_le_root (flatten X) (flatten Y)
  rwa [cross,flatten_gram,flatten_gram,xx,yy,xy] at h

theorem lift [Nonempty T] {A : M S} {B : M (T×S)} (ha : A.PosSemidef) (hb : IsDensityMatrix B) :
    ∃ W : M (T×S), W.PosSemidef ∧ traceLeft W=A ∧ rootFidelity A (traceLeft B)=rootFidelity W B := by
  obtain ⟨X,Y,xx,yy,xy⟩ := witnesses ha (SymmetryResource.partial_state hb).1
  let C := CFC.sqrt B
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=B := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hb.1.nonneg
  obtain ⟨D,H,yd,yh,dh⟩ := align Y (flatten C) (by rw [yy,flatten_gram,cc])
  let Z : M (T×S) := fun a b => (X*D) a.2 (a.1,b)
  have flat : flatten Z=X*D := rfl
  let t0 : T := Classical.choice inferInstance
  let L : Matrix (T×S) (S⊕S) ℂ := fun a j => if a.1=t0 then (X*H) a.2 j else 0
  have rem : traceLeft (L*Lᴴ)=(X*H)*(X*H)ᴴ := by
    ext s t
    change (∑ i : T,∑ j, (if i=t0 then (X*H) s j else 0) * star (if i=t0 then (X*H) t j else 0))=_
    simp [apply_ite,ite_mul,mul_ite,Finset.sum_ite_irrel,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
  let W := Z*Zᴴ+L*Lᴴ
  have wp : W.PosSemidef := (posSemidef_self_mul_conjTranspose Z).add (posSemidef_self_mul_conjTranspose L)
  have wm : traceLeft W=A := by
    have add : traceLeft W=traceLeft (Z*Zᴴ)+traceLeft (L*Lᴴ) := by ext; simp [W,traceLeft,Finset.sum_add_distrib]
    rw [add,← flatten_gram,flat,rem]
    calc (X*D)*(X*D)ᴴ+(X*H)*(X*H)ᴴ = X*(D*Dᴴ+H*Hᴴ)*Xᴴ := by simp [conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
         _ = A := by rw [dh,Matrix.mul_one,xx]
  have overlap : (Z*Cᴴ).trace.re=rootFidelity A (traceLeft B) := by
    have eq : (X*D)*(Y*D)ᴴ+(X*H)*(Y*H)ᴴ=X*Yᴴ := calc
      _ = X*(D*Dᴴ+H*Hᴴ)*Yᴴ := by simp [conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = _ := by rw [dh,Matrix.mul_one]
    rw [yh,conjTranspose_zero,Matrix.mul_zero,add_zero,yd] at eq
    rw [← cross,flat,eq,xy]
  have low := PartialTraceFidelity.overlap_le_root (fromCols Z L) (fromCols C (0 : Matrix (T×S) (S⊕S) ℂ))
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows,conjTranspose_zero,
    Matrix.mul_zero,add_zero,cc,overlap] at low
  exact ⟨W,wp,wm,le_antisymm low (wm ▸ marginal_bound wp hb.1)⟩

private theorem trace_left {A : M (T×S)} : (traceLeft A).trace=A.trace := by
  change (∑ j,∑ i,A (i,j) (i,j))=∑ z,A z z
  rw [Finset.sum_comm,Fintype.sum_prod_type]

private theorem sq_mono {A B : M S} {c : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : rootFidelity A B ≤ c) : rootFidelity A B^2 ≤ c^2 := by
  apply pow_le_pow_left₀ _ h
  rw [PartialTraceFidelity.root_eq ha hb]
  exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg).1

theorem operational [Nonempty S] [Fintype G] [Group G] [Nonempty T] (U : G →* Matrix.unitaryGroup (T×S) ℂ)
    (rho : M S) (hr : IsDensityMatrix rho) (v : EuclideanSpace ℂ (P×S)) (pur : traceLeft (pureDensity v)=rho) :
    let Q := symmetryControlAverage (fun g => (U g).val)
    (Q ≠ 0 → TestIdentity v Q rho (BSE (fun g => (U g).val))) ∧
    (Q = 0 → IsGreatest (proverValues v Q) 0 ∧ ¬∃ Y,BSE (fun g => (U g).val) Y) := by
  intro Q
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  have ctrl (X : M (T×S)) : controlReturnProbability Q X=effectProb Q X := by
    simp only [controlReturnProbability,show Qᴴ=Q from ph,show Q*Q=Q from pp]
  constructor
  · intro nz
    obtain ⟨B,hB⟩ := SymmetryResource.feasible_state_projector ph pp nz
    have ne : ∃ Y,BSE (fun g => (U g).val) Y :=
      ⟨traceLeft B,SymmetryResource.partial_state hB.1,B,hB,rfl⟩
    obtain ⟨Y,hy,best⟩ := SymmetryResource.greatest rho hr _ (SymmetryResource.compact_bse _) ne (fun _ h => h.1)
    have upper (N : Superop P T) (hn : IsChannel N) :
        controlReturnProbability Q (firstChannel N (pureDensity v)) ≤ rootFidelity rho Y^2 := by
      let W := firstChannel N (pureDensity v)
      have wm : traceLeft W=rho := (retained hn _).trans pur
      have hw : IsDensityMatrix W := ⟨positive hn v,by rw [← trace_left,wm,hr.2]⟩
      obtain ⟨Z,hZ,e⟩ := (ProjectorOpt.optimum ph pp nz hw).1
      rw [ctrl]; change effectProb Q W ≤ _; rw [e]
      have up := marginal_bound hw.1 hZ.1.1
      rw [wm] at up
      exact (sq_mono hw.1 hZ.1.1 up).trans (best.2 ⟨traceLeft Z,⟨SymmetryResource.partial_state hZ.1,Z,hZ,rfl⟩,rfl⟩)
    refine ⟨_,⟨?_,?_⟩,best⟩
    · obtain ⟨_,Z,hZ,hm⟩ := hy
      obtain ⟨W,wp,wm,we⟩ := lift hr.1 hZ.1
      have wh : IsDensityMatrix W := ⟨wp,by rw [← trace_left,wm,hr.2]⟩
      obtain ⟨N,hn,eq⟩ := realize v W wp (pur.trans wm.symm)
      have lo := (ProjectorOpt.optimum ph pp nz wh).2 (show rootFidelity W Z^2 ∈ symmetryFidelityValues W (Bose Q) from ⟨Z,hZ,rfl⟩)
      rw [← we,hm] at lo
      refine ⟨N,hn,le_antisymm ?_ (upper N hn)⟩
      rwa [eq,ctrl]
    · rintro _ ⟨N,hn,rfl⟩; exact upper N hn
  · intro zero
    have any : ∃ N : Superop P T,IsChannel N := by
      classical
      let t0 : T := Classical.choice inferInstance
      let E (p : P) : Matrix T P ℂ := Matrix.single t0 p 1
      let e := (Fintype.equivFin P).symm
      refine ⟨krausApply E,⟨_,fun j => E (e j),?_,?_⟩⟩
      · unfold IsKrausFamily; rw [Equiv.sum_comp e (fun p => (E p)ᴴ*E p)]
        simp [E,conjTranspose_single,single_mul_single_same,sum_single_one]
      · intro X; exact (Equiv.sum_comp e (fun p => E p*X*(E p)ᴴ)).symm
    obtain ⟨N,hn⟩ := any
    refine ⟨⟨⟨N,hn,?_⟩,?_⟩,?_⟩
    · simp [zero,controlReturnProbability,effectProb]
    · rintro _ ⟨F,hF,rfl⟩; simp [zero,controlReturnProbability,effectProb]
    · rintro ⟨Y,_,W,⟨hw,supp⟩,_⟩
      change W=Q*W*Q at supp; rw [zero] at supp; simp at supp
      have ht := hw.2; simp [supp] at ht
end ExtensionFidelity
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace InvariantLift
variable {G I : Type*} [Fintype I] [DecidableEq I]
local notation:max "M" A:arg => Matrix A A ℂ
def coeff (v : EuclideanSpace ℂ (I×I)) : M I := fun i j => v (i,j)
theorem gram (v : EuclideanSpace ℂ (I×I)) : traceRight (pureDensity v)=coeff v*(coeff v)ᴴ := by
  ext i j; simp [traceRight,pureDensity,coeff,mul_apply,conjTranspose_apply,Complex.star_def]
theorem trace_gram (v : EuclideanSpace ℂ (I×I)) :
    (coeff v*(coeff v)ᴴ).trace.re=‖v‖^2 := by
  simp [PiLp.norm_sq_eq_of_L2,trace,diag,mul_apply,conjTranspose_apply,coeff,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Fintype.sum_prod_type,Complex.re_sum,← Complex.ofReal_pow]
theorem cov (A : M I) (v : EuclideanSpace ℂ (I×I)) :
    coeff (act (Matrix.kronecker A (A.map conj)) v)=A*coeff v*Aᴴ := by
  ext i j
  change (∑ p : I×I, (A i p.1 * conj (A j p.2))*v p)=_
  simp only [Fintype.sum_prod_type,Matrix.mul_apply,Matrix.conjTranspose_apply,coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  change _ = _ * conj _; ring

theorem purify {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (U : G → Matrix.unitaryGroup (R×S) ℂ) (rho : M S) (hr : IsDensityMatrix rho) :
    SE (fun g => (U g).val) rho ↔ ∃ v : EuclideanSpace ℂ ((R×S)×(R×S)), ‖v‖=1 ∧
      traceLeft (traceRight (pureDensity v))=rho ∧ ∀ g,v=act (conjugateTensorAction (fun h => (U h).val) g) v := by
  constructor
  · rintro ⟨_,X,⟨hx,inv⟩,hm⟩
    let C := CFC.sqrt X
    have cp := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
    have ch : Cᴴ=C := cp.1.eq
    have cc : C*C=X := CFC.sqrt_mul_sqrt_self _ hx.1.nonneg
    let v := WithLp.toLp 2 (fun p : (R×S)×(R×S) => C p.1 p.2)
    have cv : coeff v=C := rfl
    have gv : traceRight (pureDensity v)=X := by rw [gram,cv,ch,cc]
    have tr := trace_gram v
    rw [cv,ch,cc,hx.2] at tr
    refine ⟨v,by have := norm_nonneg v; norm_num at tr; nlinarith,gv ▸ hm,?_⟩
    intro g
    let A := (U g).val
    have unit : Aᴴ*A=1 := Unitary.coe_star_mul_self _
    have fixed : C=A*C*Aᴴ := by
      apply CFC.sqrt_unique
      · calc
          _ = A*(C*C)*Aᴴ := by simp only [Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,unit,Matrix.one_mul]
          _ = X := by rw [cc]; exact (inv g).symm
      · exact (cp.mul_mul_conjTranspose_same A).nonneg
    have eq := (cov A v).trans (cv ▸ fixed.symm)
    apply WithLp.ofLp_injective; funext p
    exact (congrFun (congrFun eq p.1) p.2).symm
  · rintro ⟨v,hv,hm,inv⟩
    let C := coeff v
    have ht : (C*Cᴴ).trace=1 := by
      apply Complex.ext
      · simpa [C,hv] using trace_gram v
      · exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose C).trace_nonneg).2.symm
    refine ⟨hr,C*Cᴴ,⟨⟨posSemidef_self_mul_conjTranspose C,ht⟩,?_⟩,by simpa [gram,C] using hm⟩
    intro g
    let A := (U g).val
    have fixed : C=A*C*Aᴴ := (congrArg coeff (inv g)).trans (cov A v)
    have unit : Aᴴ*A=1 := Unitary.coe_star_mul_self _
    calc C*Cᴴ = (A*C*Aᴴ)*(A*C*Aᴴ)ᴴ := congrArg (fun Z => Z*Zᴴ) fixed
         _ = _ := by simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,unit,one_mul]; rfl

theorem law [Group G] (U : G → Matrix.unitaryGroup I ℂ) (hu : IsProjectiveUnitaryLift U) (g h : G) :
    conjugateTensorAction (fun a => (U a).val) g * conjugateTensorAction (fun a => (U a).val) h =
    conjugateTensorAction (fun a => (U a).val) (g*h) := by
  obtain ⟨z,hz,eq⟩ := hu g h
  unfold conjugateTensorAction; dsimp only
  rw [show (U g).val.kronecker ((U g).val.map conj) * (U h).val.kronecker ((U h).val.map conj) = ((U g).val*(U h).val).kronecker (((U g).val.map conj)*((U h).val.map conj)) from (Matrix.mul_kronecker_mul _ _ _ _).symm,eq]
  have cm (A B : M I) : (A.map conj)*(B.map conj)=(A*B).map conj := by
    ext; simp [Matrix.mul_apply,Matrix.map_apply]
  have cs (A : M I) : (z • A).map conj=conj z • (A.map conj) := by ext; simp [Matrix.map_apply]
  rw [cm,cs]; ext i j
  have phase : z * conj z=1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  let B := (U g).val*(U h).val
  change B i.1 j.1 * (B.map conj) i.2 j.2 = (z * B i.1 j.1) * (conj z * (B.map conj) i.2 j.2)
  linear_combination -(B i.1 j.1) * (B.map conj) i.2 j.2 * phase

theorem fixed_average [Fintype G] [Group G] (K : G → M I) (law : ∀ g h,K g*K h=K (g*h))
    (v : EuclideanSpace ℂ I) : (∀ g,v=act (K g) v) ↔ v=act (symmetryControlAverage K) v := by
  have eq (A : M I) : v=act A v ↔ A *ᵥ v.ofLp=v.ofLp := by
    rw [eq_comm]; exact (WithLp.toLp_injective 2).eq_iff
  simp only [eq]
  constructor
  · intro h
    simp only [symmetryControlAverage,Matrix.smul_mulVec,Matrix.sum_mulVec,h,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]; simp
  · intro h g
    have gp : K g*symmetryControlAverage K=symmetryControlAverage K := by
      unfold symmetryControlAverage; rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [law]
      exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) K)
    rw [← h,Matrix.mulVec_mulVec,gp]
end InvariantLift
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace DoubledTest
variable {G I J : Type*} [Fintype G] [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation:max "M" A:arg => Matrix A A ℂ

def doubled (U : G → Matrix.unitaryGroup I ℂ) (hu : IsProjectiveUnitaryLift U) :
    G →* Matrix.unitaryGroup (I×I) ℂ := by
  let A g := conjugateTensorAction (fun j => (U j).val) g
  have unit g : A g ∈ Matrix.unitaryGroup (I×I) ℂ :=
    Matrix.kronecker_mem_unitary (U g).property (Matrix.map_star_mem_unitaryGroup_iff.mpr (U g).property)
  let f g : Matrix.unitaryGroup (I×I) ℂ := ⟨A g,unit g⟩
  have law g h : f g*f h=f (g*h) := Subtype.ext (InvariantLift.law U hu g h)
  exact { toFun := f, map_mul' := fun g h => (law g h).symm,
          map_one' := by have e := law 1 1; rw [mul_one] at e; exact mul_left_cancel (e.trans (mul_one _).symm) }

def transport (e : J ≃ I) (V : G →* Matrix.unitaryGroup I ℂ) : G →* Matrix.unitaryGroup J ℂ where
  toFun g := ⟨(V g).val.submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_submatrix,submatrix_mul_equiv,
      show (V g).val*(V g).valᴴ=1 from Unitary.coe_mul_star_self _]; simp⟩
  map_mul' g h := by apply Subtype.ext; change (V (g*h)).val.submatrix e e = _; rw [map_mul]; exact (submatrix_mul_equiv _ _ _ _ _).symm
  map_one' := by apply Subtype.ext; change (V 1).val.submatrix e e = 1; simp

def avg (V : G →* Matrix.unitaryGroup I ℂ) := symmetryControlAverage (fun g => (V g).val)
theorem avg_move (e : J ≃ I) (V : G →* Matrix.unitaryGroup I ℂ) :
    avg (transport e V)=(avg V).submatrix e e := by
  ext i j; simp [avg,symmetryControlAverage,Matrix.smul_apply,Matrix.sum_apply,transport]

theorem supported_move (e : J ≃ I) {P W : M I} (hw : Bose P W) :
    Bose (P.submatrix e e) (W.submatrix e e) := by
  refine ⟨⟨hw.1.1.submatrix _,?_⟩,?_⟩
  · exact (Equiv.sum_comp e (fun i => W i i)).trans hw.1.2
  · rw [submatrix_mul_equiv,submatrix_mul_equiv,← hw.2]

private theorem trace_right (W : M (I×I)) : (traceRight W).trace=W.trace := by
  simp [traceRight,trace,diag,Fintype.sum_prod_type]

private theorem col_action (A C : M I) :
    let v := WithLp.toLp 2 (fun p : I×I => C p.1 p.2)
    InvariantLift.coeff (act (A.kronecker (A.map conj)) v)=A*C*Aᴴ :=
  InvariantLift.cov _ _

theorem characterization (U : G → Matrix.unitaryGroup I ℂ) (hu : IsProjectiveUnitaryLift U) (A : M I) :
    QAlgorithms.Papers.Independent.Extend50.P47.Sym (fun g => (U g).val) A ↔
      ∃ W : M (I×I), Bose (avg (doubled U hu)) W ∧ traceRight W=A := by
  let V := doubled U hu
  let Q := avg V
  have qh : Qᴴ=Q := (SymmetryResource.group_projector V).1
  have real_action g : (V g).val=conjugateTensorAction (fun j => (U j).val) g := rfl
  constructor
  · rintro ⟨ha,hi⟩
    let C := CFC.sqrt A
    have cp := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have ch : Cᴴ=C := cp.1.eq
    have cc : C*C=A := CFC.sqrt_mul_sqrt_self _ ha.1.nonneg
    let v := WithLp.toLp 2 (fun p : I×I => C p.1 p.2)
    have fix (g) : C=(U g).val*C*(U g).valᴴ := by
      apply CFC.sqrt_unique
      · calc _ = (U g).val*(C*C)*(U g).valᴴ := by simp only [Matrix.mul_assoc,← Matrix.mul_assoc (U g).valᴴ (U g).val,show (U g).valᴴ*(U g).val=1 from Unitary.coe_star_mul_self _,Matrix.one_mul]
             _ = A := by rw [cc]; exact (hi g).symm
      · exact (cp.mul_mul_conjTranspose_same _).nonneg
    have fixed : v=act Q v := by
      apply (InvariantLift.fixed_average _ (InvariantLift.law U hu) v).mp
      intro g
      have e := (col_action (U g).val C).trans (fix g).symm
      apply WithLp.ofLp_injective; funext p
      exact (congrFun (congrFun e p.1) p.2).symm
    let L : Matrix (I×I) Unit ℂ := fun p _ => v p
    have ql : Q*L=L := by
      ext i j; exact congrFun (congrArg WithLp.ofLp fixed.symm) i
    have lq : Lᴴ*Q=Lᴴ := by simpa only [conjTranspose_mul,qh] using congrArg Matrix.conjTranspose ql
    have gram : L*Lᴴ=pureDensity v := by
      ext i j; change (∑ k : Unit, L i k * star (L j k)) = _; simp [L,pureDensity,Complex.star_def]
    have marg : traceRight (L*Lᴴ)=A := by rw [gram,InvariantLift.gram,show InvariantLift.coeff v=C from rfl,ch,cc]
    refine ⟨_,⟨⟨posSemidef_self_mul_conjTranspose L,by rw [← trace_right,marg,ha.2]⟩,?_⟩,marg⟩
    change L*Lᴴ=Q*(L*Lᴴ)*Q; rw [← Matrix.mul_assoc,ql,Matrix.mul_assoc,lq]
  · rintro ⟨W,⟨hw,hs⟩,rfl⟩
    let D := CFC.sqrt W
    have dh : Dᴴ=D := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
    have dd : D*Dᴴ=W := by rw [dh]; exact CFC.sqrt_mul_sqrt_self _ hw.1.nonneg
    let L := Q*D
    have ll : L*Lᴴ=W := by
      change (Q*D)*(Q*D)ᴴ=W
      rw [conjTranspose_mul,qh,← Matrix.mul_assoc,Matrix.mul_assoc Q D,dd]; exact hs.symm
    let C (j : I×I) : M I := fun a b => L (a,b) j
    have sum : traceRight W=∑ j,C j*(C j)ᴴ := by
      rw [← ll]; ext i k
      simp only [Matrix.sum_apply,traceRight,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,C]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _; rfl
    refine ⟨⟨sum ▸ posSemidef_sum _ (fun j _ => posSemidef_self_mul_conjTranspose (C j)),(trace_right W).trans hw.2⟩,?_⟩
    intro g
    have gq : (V g).val*Q=Q := by
      unfold Q avg symmetryControlAverage; rw [Matrix.mul_smul,Matrix.mul_sum]
      have m h : (V g).val*(V h).val=(V (g*h)).val := by rw [map_mul]; rfl
      simp_rw [m]; exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (V h).val))
    have gl : (V g).val*L=L := by dsimp [L]; rw [← Matrix.mul_assoc,gq]
    have f (j) : (U g).val*C j*(U g).valᴴ=C j := by
      rw [← col_action]; ext a b
      exact congrFun (congrFun gl (a,b)) j
    rw [sum,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    calc _ = ((U g).val*C j*(U g).valᴴ)*((U g).val*C j*(U g).valᴴ)ᴴ := by rw [f]
         _ = _ := by simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc (U g).valᴴ (U g).val,show (U g).valᴴ*(U g).val=1 from Unitary.coe_star_mul_self _,Matrix.one_mul]
end DoubledTest
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace DoubledTest
variable {G I J R S P : Type*} [Fintype G] [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] [DecidableEq S] [Nonempty S] [Fintype R] [DecidableEq R] [Nonempty R] [Fintype P] [DecidableEq P]
local notation:max "M" A:arg => Matrix A A ℂ
private theorem move_exists {D : Type*} (e : J ≃ I) (Q : M I) (a : M J → D) (b : M I → D)
    (hm : ∀ W, a (W.submatrix e e)=b W) (X : D) :
    (∃ Z,Bose (Q.submatrix e e) Z ∧ a Z=X) ↔ ∃ W,Bose Q W ∧ b W=X := by
  constructor
  · rintro ⟨Z,hz,hx⟩
    let W := Z.submatrix e.symm e.symm
    have back : W.submatrix e e=Z := by ext; simp [W,submatrix_apply]
    have q : (Q.submatrix e e).submatrix e.symm e.symm=Q := by ext; simp [submatrix_apply]
    exact ⟨W,q ▸ supported_move e.symm hz,(hm W).symm.trans (back ▸ hx)⟩
  · rintro ⟨W,hw,hx⟩
    exact ⟨_,supported_move e hw,(hm W).trans hx⟩

private theorem nonzero [Nonempty I] (U : G → unitaryGroup I ℂ) (hu : IsProjectiveUnitaryLift U)
    (e : J ≃ (I×I)) : avg (transport e (doubled U hu)) ≠ 0 := by
  let d : ℝ := Fintype.card I
  let X : M I := (d⁻¹ : ℝ) • 1
  have dx : IsDensityMatrix X := by
    have dp : 0<d := by dsimp [d]; positivity
    refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr dp.le),?_⟩
    simp [X,Matrix.trace_smul,d,Complex.real_smul,smul_eq_mul] <;> field_simp
  have hx : QAlgorithms.Papers.Independent.Extend50.P47.Sym (fun g => (U g).val) X := by
    refine ⟨dx,fun g => ?_⟩
    simp [X,Matrix.mul_smul,Matrix.smul_mul,show (U g).val*(U g).valᴴ=1 from Unitary.coe_mul_star_self _]
  obtain ⟨W,hw,_⟩ := (characterization U hu X).mp hx
  obtain ⟨dens,supp⟩ := supported_move e hw
  intro zero
  rw [avg_move] at zero
  rw [zero] at supp
  simp only [Matrix.zero_mul,Matrix.mul_zero] at supp
  have ht := dens.2
  simp [supp] at ht

private def regroup (R S : Type*) : ((R×(R×S))×S) ≃ ((R×S)×(R×S)) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem direct (U : G → unitaryGroup S ℂ) (hu : IsProjectiveUnitaryLift U)
    (rho : M S) (hr : IsDensityMatrix rho) (v : EuclideanSpace ℂ (P×S)) (hv : traceLeft (pureDensity v)=rho) :
    TestIdentity v (symTest (fun g => (U g).val)) rho (QAlgorithms.Papers.Independent.Extend50.P47.Sym (fun g => (U g).val)) := by
  let e := Equiv.prodComm S S
  let V := doubled U hu
  let K := transport e V
  have family : BSE (fun g => (K g).val)=QAlgorithms.Papers.Independent.Extend50.P47.Sym (fun g => (U g).val) := by
    funext A; apply propext
    change (IsDensityMatrix A ∧ ∃ Z,Bose (avg (transport e V)) Z ∧ traceLeft Z=A) ↔ _
    rw [avg_move,move_exists e (avg V) traceLeft traceRight (fun _ => rfl) A,← characterization U hu]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have h := (ExtensionFidelity.operational K rho hr v hv).1 (nonzero U hu e)
  rw [family] at h; exact h

theorem extended (U : G → unitaryGroup (R×S) ℂ) (hu : IsProjectiveUnitaryLift U)
    (rho : M S) (hr : IsDensityMatrix rho) (v : EuclideanSpace ℂ (P×S)) (hv : traceLeft (pureDensity v)=rho) :
    TestIdentity v (seTest (fun g => (U g).val)) rho (SE (fun g => (U g).val)) := by
  let e := regroup R S
  let V := doubled U hu
  let K := transport e V
  have marginal (W : M ((R×S)×(R×S))) : traceLeft (W.submatrix e e)=traceLeft (traceRight W) := by
    ext s t; change (∑ j : R×(R×S), W ((j.1,s),j.2) ((j.1,t),j.2))=∑ i, ∑ k,W ((i,s),k) ((i,t),k)
    rw [Fintype.sum_prod_type]
  have family : BSE (fun g => (K g).val)=SE (fun g => (U g).val) := by
    funext A; apply propext
    change (IsDensityMatrix A ∧ ∃ Z,Bose (avg (transport e V)) Z ∧ traceLeft Z=A) ↔ IsDensityMatrix A ∧ _
    rw [avg_move,move_exists e (avg V) traceLeft (fun W => traceLeft (traceRight W)) marginal A]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨W,hw,hm⟩
      exact ⟨_,(characterization U hu _).mpr ⟨W,hw,rfl⟩,hm⟩
    · rintro ⟨X,hx,hm⟩
      obtain ⟨W,hw,rfl⟩ := (characterization U hu X).mp hx
      exact ⟨W,hw,hm⟩
  have h := (ExtensionFidelity.operational K rho hr v hv).1 (nonzero U hu e)
  change TestIdentity v (avg (transport e V)) rho _ at h
  rw [avg_move,family] at h
  exact h
end DoubledTest
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
namespace FaithfulOpt
variable {I J P G : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
local notation:max "M" A:arg => Matrix A A ℂ
private theorem witnesses {A B : M I} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix I (I⊕I) ℂ,X*Xᴴ=A ∧ Y*Yᴴ=B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  obtain ⟨T,hd,he⟩ := SymmetryResource.block_attain ha hb
  let C := CFC.sqrt (fromBlocks A Tᴴ T B)
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=fromBlocks A Tᴴ T B := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hd.nonneg
  have eq := SymmetryResource.gram_rows C.toRows₁ C.toRows₂
  rw [fromRows_toRows,cc] at eq
  obtain ⟨xx,xy,_,yy⟩ := fromBlocks_inj.mp eq
  refine ⟨_,_,xx.symm,yy.symm,?_⟩
  simpa only [← xy,trace_conjTranspose,RCLike.star_def,Complex.conj_re] using he

theorem bounds {A B : M I} (ha : IsDensityMatrix A) (hb : IsDensityMatrix B) :
    rootFidelity A B^2 ≤ 1 ∧ (rootFidelity A B^2=1 ↔ A=B) := by
  obtain ⟨X,Y,xx,yy,xy⟩ := witnesses ha.1 hb.1
  let Z := X-Y
  have pos := posSemidef_self_mul_conjTranspose Z
  have pair : (Y*Xᴴ).trace.re=(X*Yᴴ).trace.re := by
    rw [show Y*Xᴴ=(X*Yᴴ)ᴴ by simp,trace_conjTranspose]; rfl
  have gap : (Z*Zᴴ).trace.re=2-2*rootFidelity A B := by
    simp only [Z,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re,xx,yy,ha.2,hb.2,pair,xy,Complex.one_re]; ring
  have tr := Complex.nonneg_iff.mp pos.trace_nonneg
  have nn : 0≤rootFidelity A B := by
    rw [PartialTraceFidelity.root_eq ha.1 hb.1]
    exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg).1
  have upper : rootFidelity A B ≤ 1 := by linarith [tr.1]
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr upper) (by linarith : 0 ≤ 1+rootFidelity A B)],?_,?_⟩
  · intro h
    have one : rootFidelity A B=1 := by nlinarith [sq_nonneg (rootFidelity A B-1)]
    have g : Z*Zᴴ=0 := pos.trace_eq_zero_iff.mp (Complex.ext (by simp [gap,one]) (by simpa using tr.2.symm))
    have e : X=Y := sub_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp g)
    rw [← xx,← yy,e]
  · rintro rfl
    have lo := PartialTraceFidelity.overlap_le_root X X
    rw [xx,ha.2] at lo
    have : rootFidelity A A=1 := le_antisymm upper (by simpa using lo)
    simp [this]

theorem density (v : EuclideanSpace ℂ (P×I)) (hv : ‖v‖=1) : IsDensityMatrix (traceLeft (pureDensity v)) := by
  apply SymmetryResource.partial_state
  refine ⟨Matrix.posSemidef_vecMulVec_self_star (v : P×I → ℂ),?_⟩
  have h := PiLp.norm_sq_eq_of_L2 _ v
  rw [hv] at h
  apply Complex.ext
  · simpa [trace,diag,pureDensity,Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow] using h.symm
  · simp [trace,diag,pureDensity,Complex.im_sum,Complex.mul_conj]

theorem test [Fintype G] [Group G] [Nonempty I] (U : G → unitaryGroup I ℂ) (hu : IsProjectiveUnitaryLift U)
    (rho : M I) (v : EuclideanSpace ℂ (P×I)) (hv : ‖v‖=1) (pur : traceLeft (pureDensity v)=rho) :
    ∃ t, IsGreatest (proverValues v (symTest (fun g => (U g).val))) t ∧
      IsGreatest (symmetryFidelityValues rho (QAlgorithms.Papers.Independent.Extend50.P47.Sym (fun g => (U g).val))) t ∧
      (t=1 ↔ ∀ g,rho=(U g).val*rho*(U g).valᴴ) := by
  have hr := pur ▸ density v hv
  obtain ⟨t,hp,hf⟩ := DoubledTest.direct U hu rho hr v pur
  obtain ⟨Y,hy,eq⟩ := hf.1
  have b := bounds hr hy.1
  refine ⟨t,hp,hf,?_,?_⟩
  · intro one
    have e := b.2.mp (eq.symm.trans one)
    exact e ▸ hy.2
  · intro inv
    have self := (bounds hr hr).2.mpr rfl
    have lo := hf.2 (show 1 ∈ symmetryFidelityValues rho _ from ⟨rho,⟨hr,inv⟩,self.symm⟩)
    exact le_antisymm (eq ▸ b.1) lo
end FaithfulOpt
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)
open scoped ComplexConjugate MatrixOrder ComplexOrder
namespace ChoiAction
variable {G A B J : Type*} [Group G] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J]
local notation:max "M" T:arg => Matrix T T ℂ
def rep (U : G → unitaryGroup A ℂ) (V : G → unitaryGroup B ℂ) (g : G) : unitaryGroup (A×B) ℂ :=
  ⟨_,Matrix.kronecker_mem_unitary (Matrix.map_star_mem_unitaryGroup_iff.mpr (U g).property) (V g).property⟩
theorem lift (U : G → unitaryGroup A ℂ) (V : G → unitaryGroup B ℂ)
    (hu : IsProjectiveUnitaryLift U) (hv : IsProjectiveUnitaryLift V) : IsProjectiveUnitaryLift (rep U V) := by
  intro g h
  obtain ⟨z,zn,zu⟩ := hu g h
  obtain ⟨w,wn,wv⟩ := hv g h
  refine ⟨conj z*w,by simp [norm_mul,zn,wn],?_⟩
  change ((U (g*h)).val.map conj).kronecker (V (g*h)).val=_
  rw [zu,wv]
  change _ = (conj z*w) • ((((U g).val.map conj).kronecker (V g).val)*(((U h).val.map conj).kronecker (V h).val))
  rw [show (((U g).val.map conj).kronecker (V g).val)*(((U h).val.map conj).kronecker (V h).val) = (((U g).val.map conj)*((U h).val.map conj)).kronecker ((V g).val*(V h).val) from (Matrix.mul_kronecker_mul _ _ _ _).symm]
  have m (C D : M A) : (C*D).map conj=(C.map conj)*(D.map conj) := by ext; simp [Matrix.map_apply,Matrix.mul_apply]
  rw [← m]; ext i j
  change conj (z*_) * (w*_)=(conj z*w)*(conj _*_)
  rw [map_mul]; ring

def cols (E : J → Matrix B A ℂ) : Matrix (A×B) J ℂ := fun i k => E k i.2 i.1
theorem choi (E : J → Matrix B A ℂ) :
    normalizedChoi (krausApply E)=(Fintype.card A : ℂ)⁻¹ • (cols E*(cols E)ᴴ) := by
  ext i j
  simp [normalizedChoi,krausApply,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,Matrix.conjTranspose_apply,
    cols,Matrix.smul_apply,ite_and,Finset.sum_ite_irrel,div_eq_inv_mul]
theorem col_conj (U : M A) (V : M B) (E : J → Matrix B A ℂ) :
    cols (fun k => V*E k*Uᴴ)=(U.map conj).kronecker V*cols E := by
  ext i k
  change (V*E k*Uᴴ) i.2 i.1=_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.map_apply,cols,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  change _ * star _ = conj _ * _ * _
  rw [Complex.star_def]; ring

theorem conjugated (U : M A) (V : M B) (E : J → Matrix B A ℂ) :
    normalizedChoi (krausApply (fun k => V*E k*Uᴴ))=
      (U.map conj).kronecker V * normalizedChoi (krausApply E) * ((U.map conj).kronecker V)ᴴ := by
  rw [choi,choi,col_conj]
  simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,conjTranspose_mul]

private theorem basis_sum (E : J → Matrix B A ℂ) (X : M A) :
    krausApply E X=∑ i,∑ j,X i j • krausApply E (Matrix.single i j 1) := by
  have split : X=∑ i,∑ j,X i j • Matrix.single i j 1 := by
    ext a b; simp [Matrix.sum_apply,Matrix.single_apply,Matrix.smul_apply,ite_and,Finset.sum_ite_irrel]
  unfold krausApply
  conv_lhs => rw [split]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]

theorem injective_on_kraus [Nonempty A] (E F : J → Matrix B A ℂ)
    (eq : normalizedChoi (krausApply E)=normalizedChoi (krausApply F)) : krausApply E=krausApply F := by
  have base (i j : A) : krausApply E (Matrix.single i j 1)=krausApply F (Matrix.single i j 1) := by
    ext a b; have h := congrFun (congrFun eq (i,a)) (j,b)
    exact (div_left_inj' (by positivity : (Fintype.card A : ℂ) ≠ 0)).mp h
  funext X; rw [basis_sum E,basis_sum F]; simp_rw [base]

theorem covariance [Nonempty A] (U : G → unitaryGroup A ℂ) (V : G → unitaryGroup B ℂ)
    (N : Superop A B) (hn : IsChannel N) :
    (∀ g,normalizedChoi N=(rep U V g).val*normalizedChoi N*(rep U V g).valᴴ) ↔
      IsOperatorCovariant (fun g => (U g).val) (fun g => (V g).val) N := by
  obtain ⟨n,E,_,en⟩ := hn
  obtain rfl : N=krausApply E := funext en
  have calcN (g) (X : M A) : krausApply (fun k => (V g).val*E k*(U g).valᴴ) X =
      (V g).val * krausApply E ((U g).valᴴ*X*(U g).val) * (V g).valᴴ := by
    simp [krausApply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc,conjTranspose_mul]
  constructor
  · intro h g X
    have eq := injective_on_kraus E _ ((h g).trans (conjugated (U g).val (V g).val E).symm)
    have e := (congrFun eq ((U g).val*X*(U g).valᴴ)).trans (calcN _ _)
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc (U g).valᴴ (U g).val,Unitary.coe_star_mul_self,Matrix.mul_one,Matrix.one_mul,show (U g).valᴴ*(U g).val=1 from Unitary.coe_star_mul_self _] using e
  · intro h g
    apply Eq.trans _ (conjugated (U g).val (V g).val E)
    apply congrArg normalizedChoi; funext X
    rw [calcN,← h g]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (U g).val (U g).valᴴ,show (U g).val*(U g).valᴴ=1 from Unitary.coe_mul_star_self _,Matrix.mul_one,Matrix.one_mul]
end ChoiAction
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
namespace POVMAction
variable {S X G : Type*} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [Group G]
local notation:max "M" T:arg => Matrix T T ℂ
theorem channel (L : X → M S) (hl : IsPOVM L) : IsChannel (povmOutcomeChannel L) := by
  let C x := CFC.sqrt (L x)
  have ch x : (C x)ᴴ=C x := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc x : (C x)ᴴ*C x=L x := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (hl.1 x).nonneg
  let E (k : X×S) : Matrix X S ℂ := Matrix.single k.1 k.2 (1:ℂ)*C k.1
  let e := (Fintype.equivFin (X×S)).symm
  refine ⟨_,fun j => E (e j),?_,?_⟩
  · unfold IsKrausFamily; rw [Equiv.sum_comp e (fun k => (E k)ᴴ*E k),Fintype.sum_prod_type]
    convert hl.2 using 1
    apply Finset.sum_congr rfl; intro x _
    have eq (i : S) : (E (x,i))ᴴ*E (x,i)=(C x)ᴴ*Matrix.single i i (1:ℂ)*C x := by
      simp [E,conjTranspose_mul,conjTranspose_single,Matrix.mul_assoc,← Matrix.mul_assoc (Matrix.single i x _) (Matrix.single x i _),single_mul_single_same]
    simp_rw [eq]; rw [← Matrix.sum_mul,← Matrix.mul_sum,sum_single_one,Matrix.mul_one,cc]
  · intro Z; unfold krausApply; rw [Equiv.sum_comp e (fun k => E k*Z*(E k)ᴴ),Fintype.sum_prod_type]
    have eq (x : X) (i : S) : E (x,i)*Z*(E (x,i))ᴴ=Matrix.single x x ((C x*Z*(C x)ᴴ) i i) := by
      calc _ = Matrix.single x i (1:ℂ)*(C x*Z*(C x)ᴴ)*Matrix.single i x (1:ℂ) := by simp [E,conjTranspose_mul,conjTranspose_single,Matrix.mul_assoc]
           _ = _ := by simp
    simp_rw [eq]
    have tr x : (C x*Z*(C x)ᴴ).trace=(L x*Z).trace := by rw [trace_mul_cycle,cc]
    ext a b; by_cases h:a=b
    · subst b; simpa [povmOutcomeChannel,Matrix.sum_apply,Matrix.single_apply,Finset.sum_ite_irrel,Matrix.trace,Matrix.diag,eq_comm] using (tr a).symm
    · simp [povmOutcomeChannel,Matrix.sum_apply,Matrix.single_apply,Matrix.diagonal_apply,h,ite_and,Finset.sum_ite_irrel]

private theorem act_left (p : Equiv.Perm X) (Z : M X) (a b : X) : (outcomeMatrix p*Z) a b=Z (p.symm a) b := by
  simp [Matrix.mul_apply,outcomeMatrix,← Equiv.symm_apply_eq p]
private theorem act_right (p : Equiv.Perm X) (Z : M X) (a b : X) : (Z*(outcomeMatrix p)ᴴ) a b=Z a (p.symm b) := by
  simp [Matrix.mul_apply,outcomeMatrix,Matrix.conjTranspose_apply,← Equiv.symm_apply_eq p,apply_ite]
def perm (pi : G →* Equiv.Perm X) (g : G) : unitaryGroup X ℂ :=
  ⟨outcomeMatrix (pi g),by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    ext a b; rw [act_right]; simp [outcomeMatrix,Matrix.one_apply]⟩
theorem lift (pi : G →* Equiv.Perm X) : IsProjectiveUnitaryLift (perm pi) := by
  intro g h; refine ⟨1,by simp,?_⟩; rw [one_smul]; ext a b
  change outcomeMatrix (pi (g*h)) a b=(outcomeMatrix (pi g)*outcomeMatrix (pi h)) a b
  rw [map_mul,act_left]; simp [outcomeMatrix,Equiv.symm_apply_eq] <;> split <;> simp_all

theorem covariance (U : G → unitaryGroup S ℂ) (pi : G →* Equiv.Perm X) (L : X → M S) :
    IsOperatorCovariant (fun g => (U g).val) (fun g => outcomeMatrix (pi g)) (povmOutcomeChannel L) ↔
      ∀ g x,(U g).valᴴ*L x*(U g).val=L ((pi g).symm x) := by
  have cycle (g x) (Z : M S) : (L x*((U g).val*Z*(U g).valᴴ)).trace=(((U g).valᴴ*L x*(U g).val)*Z).trace := by
    calc _ = ((L x*((U g).val*Z))*(U g).valᴴ).trace := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  constructor
  · intro h g x; apply Matrix.ext_iff_trace_mul_right.mpr; intro Z
    have e := congrFun (congrFun (h g Z) x) x
    simpa only [act_right,act_left,povmOutcomeChannel,diagonal_apply_eq,cycle] using e
  · intro h g Z; ext a b
    rw [act_right,act_left]; by_cases ab : a=b
    · subst b; simp [povmOutcomeChannel,cycle,h]
    · simp [povmOutcomeChannel,Matrix.diagonal_apply,ab]
end POVMAction
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

/-- PDF pp.16–17, (124)–(140). Source correction: (131),(133) print |X|;
the constructed normalized Choi state uses dim S, as (116),(134) require.
The test is relative to the supplied indexed action, (130). -/
theorem _root_.solution [Nonempty S] [Nonempty P] {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (U : G → Matrix.unitaryGroup S ℂ) (hU : IsProjectiveUnitaryLift U)
    (pi : G →* Equiv.Perm X) (L : X → Mat S) (hL : IsPOVM L)
    (psi : EuclideanSpace ℂ (P × (S × X))) (hpsi : ‖psi‖ = 1)
    (hpur : traceLeft (pureDensity psi) = normalizedChoi (povmOutcomeChannel L)) :
    ∃ v, IsGreatest (proverValues psi (symTest
      (choiFamily (fun g => (U g : Mat S)) (fun g => outcomeMatrix (pi g))))) v ∧
    IsGreatest (symmetryFidelityValues (normalizedChoi (povmOutcomeChannel L))
      (Sym (choiFamily (fun g => (U g : Mat S)) (fun g => outcomeMatrix (pi g))))) v ∧
    (v = 1 ↔ ∀ g x, (U g : Mat S)ᴴ * L x * (U g : Mat S) = L ((pi g).symm x)) := by
  let V := POVMAction.perm pi
  obtain ⟨v,p,f,h⟩ := FaithfulOpt.test (ChoiAction.rep U V) (ChoiAction.lift U V hU (POVMAction.lift pi)) _ psi hpsi hpur
  exact ⟨v,p,f,h.trans ((ChoiAction.covariance U V _ (POVMAction.channel L hL)).trans (POVMAction.covariance U pi L))⟩

end QAlgorithms.Papers.Independent.Extend50.P47

end
