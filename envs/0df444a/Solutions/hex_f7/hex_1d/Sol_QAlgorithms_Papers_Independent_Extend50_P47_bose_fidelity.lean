-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bose_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:06.420478+00:00
-- url     : https://prove2.me/submissions/0c514f16-42f8-48e1-b8fe-e9111f30c14e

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

/-- PDF p.7, Theorem 3.1. Source correction: a Bose maximum requires a nonzero
projector; the zero-projector case has zero acceptance and no comparison density. -/
theorem _root_.solution [Nonempty S] (U : G →* Matrix.unitaryGroup S ℂ)
    (rho : Mat S) (hrho : IsDensityMatrix rho) :
    controlReturnProbability (symmetryControlAverage (fun g => (U g : Mat S))) rho =
      effectProb (symmetryControlAverage (fun g => (U g : Mat S))) rho ∧
    (symmetryControlAverage (fun g => (U g : Mat S)) ≠ 0 →
      IsGreatest (symmetryFidelityValues rho (Bose (symmetryControlAverage (fun g => (U g : Mat S)))))
        (effectProb (symmetryControlAverage (fun g => (U g : Mat S))) rho)) ∧
    (symmetryControlAverage (fun g => (U g : Mat S)) = 0 →
      controlReturnProbability (symmetryControlAverage (fun g => (U g : Mat S))) rho = 0 ∧
      ¬ ∃ sigma, Bose (symmetryControlAverage (fun g => (U g : Mat S))) sigma) := by
  let P := symmetryControlAverage (fun g => (U g : Mat S))
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  have ac : controlReturnProbability P rho = effectProb P rho := by
    simp [controlReturnProbability,P,ph,pp]
  refine ⟨ac,fun hn => ProjectorOpt.optimum ph pp hn hrho,?_⟩
  intro h
  rw [h]
  constructor
  · simp [controlReturnProbability,effectProb]
  · rintro ⟨X,⟨hx,supp⟩⟩
    simp at supp
    simpa [supp] using hx.2


end QAlgorithms.Papers.Independent.Extend50.P47

end
