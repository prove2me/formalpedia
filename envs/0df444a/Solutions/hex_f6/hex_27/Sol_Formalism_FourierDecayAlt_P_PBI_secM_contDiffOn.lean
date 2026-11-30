-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.secM_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:30:57.670522+00:00
-- url     : https://prove2.me/submissions/5f288729-6a99-4576-b242-f89def4f9785

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Aux
section gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m : Type*} [Fintype m] [DecidableEq m]

theorem conjc {f : E → ℂ} (hf : ContDiffAt ℝ ∞' f x) : ContDiffAt ℝ ∞' (fun y => conj (f y)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

theorem cdiv {f g : E → ℂ} (hf : ContDiffAt ℝ ∞' f x) (hg : ContDiffAt ℝ ∞' g x) (h0 : g x ≠ 0) :
    ContDiffAt ℝ ∞' (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

theorem ofr {f : E → ℝ} (hf : ContDiffAt ℝ ∞' f x) : ContDiffAt ℝ ∞' (fun y => ((f y : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

theorem nsq {f : E → ℂ} (hf : ContDiffAt ℝ ∞' f x) : ContDiffAt ℝ ∞' (fun y => Complex.normSq (f y)) x := by
  have h1 : ContDiffAt ℝ ∞' (fun y => (f y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hf
  have h2 : ContDiffAt ℝ ∞' (fun y => (f y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hf
  simpa [Complex.normSq_apply] using (h1.mul h1).add (h2.mul h2)

theorem det {f : E → Matrix m m ℂ} (hf : MS f x) : ContDiffAt ℝ ∞' (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum (fun σ _ => contDiffAt_const.mul (contDiffAt_prod (fun i _ => hf _ _)))

theorem adj {f : E → Matrix m m ℂ} (hf : MS f x) : MS (fun y => (f y).adjugate) x := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine det (fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hf a b

theorem inv {f : E → Matrix m m ℂ} (hf : MS f x) (h0 : (f x).det ≠ 0) : MS (fun y => (f y)⁻¹) x := by
  intro i j
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((det hf).inv h0).mul (adj hf i j)

theorem mmul {l n : Type*} [Fintype l] [Fintype n] {f : E → Matrix l m ℂ} {g : E → Matrix m n ℂ}
    (hf : MS f x) (hg : MS g x) : MS (fun y => f y * g y) x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum (fun k _ => (hf i k).mul (hg k j))

theorem mH {l n : Type*} [Fintype l] [Fintype n] {f : E → Matrix l n ℂ} (hf : MS f x) : MS (fun y => (f y)ᴴ) x := by
  intro i j
  simp only [Matrix.conjTranspose_apply]
  exact conjc (hf j i)
end gen

section sp
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))

theorem cZ : MS (fun Z : G.Mat (r + 1) => (Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)) Z0 := by
  intro i j
  exact (contDiff_apply_apply (𝕜 := ℝ) (E := ℂ) i j).contDiffAt

include hT hT' hU in
theorem det0 : (Matrix.of Z0 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ).det ≠ 0 := by
  intro h
  unfold gPoly at hU
  rw [h, map_zero, zero_sub] at hU
  have : 0 ≤ T * T' * Complex.normSq ((Matrix.of Z0 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ).submatrix Fin.castSucc Fin.castSucc).det :=
    mul_nonneg (mul_pos hT hT').le (Complex.normSq_nonneg _)
  linarith

theorem c_kap (b : Fin (r+1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => kap (Matrix.of Z) b) Z0 :=
  adj (cZ Z0) b (Fin.last r)

theorem c_nk : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => nk (Matrix.of Z)) Z0 :=
  ContDiffAt.sum (fun b _ => nsq (c_kap Z0 b))

include hT hT' hU in
theorem nk0 : nk (Matrix.of Z0 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) ≠ 0 := by
  intro h
  have hz : ∀ b : Fin (r+1), (Matrix.of Z0 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ).adjugate b (Fin.last r) = 0 := by
    intro b
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg _)).1 h b (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.1 this
  have e := congrFun (congrFun (Matrix.mul_adjugate (Matrix.of Z0 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)) (Fin.last r)) (Fin.last r)
  rw [Matrix.mul_apply, Finset.sum_eq_zero (fun b _ => by rw [hz b, mul_zero]),
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  exact det0 T T' Z0 hT hT' hU e.symm

include hT hT' hU in
theorem c_ph : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => ph (Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)) Z0 := by
  have hd := det (cZ Z0)
  have h0 := det0 T T' Z0 hT hT' hU
  have hn : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => ‖(Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ).det‖) Z0 :=
    hd.norm ℝ h0
  unfold PBI.ph
  exact cdiv hd (ofr hn) (by
    rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]; exact h0)

theorem c_gP (c : ℝ) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => gPoly c (Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)) Z0 := by
  unfold gPoly
  refine (nsq (det (cZ Z0))).sub (contDiffAt_const.mul (nsq (det ?_)))
  intro i j
  exact cZ Z0 i.castSucc j.castSucc

include hT hU in
theorem c_sGT : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => sGT T T' (Matrix.of Z)) Z0 := by
  unfold PBI.sGT
  exact ((c_gP Z0 _).div_const _).sqrt (div_pos hU hT).ne'

include hT' hU in
theorem c_sGT' : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => sGT' T T' (Matrix.of Z)) Z0 := by
  unfold PBI.sGT'
  exact ((c_gP Z0 _).div_const _).sqrt (div_pos hU hT').ne'

theorem c_al (b : Fin (r+1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => al T T' (Matrix.of Z) b) Z0 := by
  unfold al
  simp only [div_eq_mul_inv]
  exact (cZ Z0 _ _).neg.mul contDiffAt_const

include hT hT' hU in
theorem c_be (b : Fin (r+1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => be T T' (Matrix.of Z) b) Z0 := by
  unfold be
  refine ((cdiv (conjc (c_kap Z0 b)) (ofr (c_nk Z0)) ?_).mul (ofr (c_sGT T T' Z0 hT hU))).mul (c_ph T T' Z0 hT hT' hU)
  rw [Ne, Complex.ofReal_eq_zero]; exact nk0 T T' Z0 hT hT' hU

include hT hT' hU in
theorem c_Heta (b c : Fin (r+1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Heta T T' (Matrix.of Z) b c) Z0 := by
  unfold Heta
  exact ((contDiffAt_const.mul (c_al T T' Z0 b)).mul (conjc (c_al T T' Z0 c))).add
    ((c_be T T' Z0 hT hT' hU b).mul (conjc (c_be T T' Z0 hT hT' hU c)))

include hT hT' hU in
theorem c_Rm : MS (fun Z : G.Mat (r + 1) => Rm T T' (Matrix.of Z)) Z0 := by
  intro i j
  unfold Rm
  simp only [Matrix.of_apply]
  exact contDiffAt_const.sub (c_Heta T T' Z0 hT hT' hU j i)

include hT hT' hU in
theorem c_Qm : MS (fun Z : G.Mat (r + 1) => Qm (Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)) Z0 := by
  intro i j
  unfold Qm
  simp only [Matrix.of_apply]
  refine cdiv ((c_kap Z0 i).mul (conjc (c_kap Z0 j))) (ofr (c_nk Z0)) ?_
  rw [Ne, Complex.ofReal_eq_zero]; exact nk0 T T' Z0 hT hT' hU

include hT hT' hU in
theorem c_Pm : MS (fun Z : G.Mat (r + 1) => Pm (Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)) Z0 := by
  intro i j
  unfold PBI.Pm
  simp only [Matrix.sub_apply]
  exact contDiffAt_const.sub (c_Qm T T' Z0 hT hT' hU i j)

include hT hT' hU in
theorem c_Km : MS (fun Z : G.Mat (r + 1) => Km T T' (Matrix.of Z)) Z0 := by
  intro i j
  unfold PBI.Km
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have P := c_Pm T T' Z0 hT hT' hU
  have R := c_Rm T T' Z0 hT hT' hU
  have Q := c_Qm T T' Z0 hT hT' hU
  exact (contDiffAt_const.mul (mmul (mmul P R) P i j)).add (mmul (mmul P R) Q i j)

include hT hT' hU in
theorem c_iH : MS (fun Z : G.Mat (r + 1) => ((Matrix.of Z : Matrix (Fin (r+1)) (Fin (r+1)) ℂ)⁻¹)ᴴ) Z0 :=
  mH (inv (cZ Z0) (det0 T T' Z0 hT hT' hU))

include hT hT' hU in
theorem c_Mf : MS (fun Z : G.Mat (r + 1) => Mf T T' (Matrix.of Z)) Z0 :=
  mmul (c_iH T T' Z0 hT hT' hU) (c_Km T T' Z0 hT hT' hU)

include hT hT' hU in
theorem c_xco (b : Fin (r+1)) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => xco T T' (Matrix.of Z) b) Z0 := by
  unfold xco
  refine ContDiffAt.prodMk (contDiffAt_pi.2 (fun a => c_Mf T T' Z0 hT hT' hU _ _)) (ContDiffAt.prodMk (contDiffAt_pi.2 (fun a => cZ Z0 _ _))
    (ContDiffAt.prodMk (c_al T T' Z0 b) (c_be T T' Z0 hT hT' hU b)))

theorem c_csmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {c : E → ℂ} {f : E → F}
    (hc : ContDiffAt ℝ ∞' c x) (hf : ContDiffAt ℝ ∞' f x) : ContDiffAt ℝ ∞' (fun y => c y • f y) x :=
  hc.smul hf

include hT hT' hU in
theorem c_y0 (b : Fin r) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => y0 T T' (Matrix.of Z) b) Z0 := by
  unfold y0
  exact ContDiffAt.sum (fun a _ => c_csmul (c_iH T T' Z0 hT hT' hU _ _) contDiffAt_const)

theorem c_hco {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f g : E → Co r}
    (hf : ContDiffAt ℝ ∞' f x) (hg : ContDiffAt ℝ ∞' g x) : ContDiffAt ℝ ∞' (fun y => hco T' (f y) (g y)) x := by
  have f1 := contDiffAt_pi.1 hf.fst
  have f2 := contDiffAt_pi.1 hf.snd.fst
  have g1 := contDiffAt_pi.1 hg.fst
  have g2 := contDiffAt_pi.1 hg.snd.fst
  unfold hco
  exact (((ContDiffAt.sum (fun a _ => (f1 a).mul (conjc (g2 a)))).add
    (ContDiffAt.sum (fun a _ => (f2 a).mul (conjc (g1 a))))).sub
    ((contDiffAt_const.mul hf.snd.snd.fst).mul (conjc hg.snd.snd.fst))).add
    (hf.snd.snd.snd.mul (conjc hg.snd.snd.snd))

include hT hT' hU in
theorem c_ysco (b : Fin r) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => ysco T T' (Matrix.of Z) b) Z0 := by
  unfold ysco
  refine (c_y0 T T' Z0 hT hT' hU b).sub (ContDiffAt.const_smul _ (ContDiffAt.sum (fun c _ => ?_)))
  exact c_csmul (c_hco T' (c_y0 T T' Z0 hT hT' hU b) (c_y0 T T' Z0 hT hT' hU c)) (c_xco T T' Z0 hT hT' hU _)

theorem c_cofco : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => cofco T T' (Matrix.of Z)) Z0 := by
  unfold cofco
  exact ContDiffAt.sum (fun a _ => c_csmul (conjc (adj (cZ Z0) (Fin.last r) a)) contDiffAt_const)

include hT hT' hU in
theorem c_pco : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => pco T T' (Matrix.of Z)) Z0 := by
  have cf := c_cofco T T' Z0
  have X := c_xco T T' Z0 hT hT' hU
  have Y := c_ysco T T' Z0 hT hT' hU
  unfold pco
  refine ((cf.sub (ContDiffAt.sum (fun c _ => c_csmul (c_hco T' cf (Y c)) (X _)))).sub
    (ContDiffAt.sum (fun b _ => c_csmul (c_hco T' cf (X _)) (Y b)))).add
    (c_csmul (by simp only [div_eq_mul_inv]; exact (c_hco T' cf (X _)).mul contDiffAt_const) (X _))

include hT hT' hU in
theorem c_nco : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => nco T T' (Matrix.of Z)) Z0 := by
  unfold nco
  refine c_csmul (cdiv (c_ph T T' Z0 hT hT' hU) (ofr (c_sGT' T T' Z0 hT' hU)) ?_) (c_pco T T' Z0 hT hT' hU)
  rw [Ne, Complex.ofReal_eq_zero]
  unfold PBI.sGT'
  exact (Real.sqrt_pos.2 (div_pos hU hT')).ne'

theorem c_cvec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ)
    {f : E → Co r} (hf : ContDiffAt ℝ ∞' f x) : ContDiffAt ℝ ∞' (fun y => cvec k z' ν' (f y)) x := by
  have f1 := contDiffAt_pi.1 hf.fst
  have f2 := contDiffAt_pi.1 hf.snd.fst
  unfold cvec
  exact (((ContDiffAt.sum (fun a _ => c_csmul (f1 a) contDiffAt_const)).add
    (ContDiffAt.sum (fun a _ => c_csmul (f2 a) contDiffAt_const))).add
    (c_csmul hf.snd.snd.fst contDiffAt_const)).add (c_csmul hf.snd.snd.snd contDiffAt_const)

include hT hT' hU in
theorem c_Yv {k : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (i : (Fin r ⊕ Fin r) ⊕ Fin 2) (l : Fin (2 * r + k + 1)) :
    ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Yv z' ν' T T' (Matrix.of Z) i l) Z0 := by
  have key : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Yv z' ν' T T' (Matrix.of Z) i) Z0 := by
    rcases i with (b | b) | j
    · exact c_cvec z' ν' (c_xco T T' Z0 hT hT' hU _)
    · exact c_cvec z' ν' (c_ysco T T' Z0 hT hT' hU _)
    · fin_cases j
      · exact c_cvec z' ν' (c_xco T T' Z0 hT hT' hU _)
      · exact c_cvec z' ν' (c_nco T T' Z0 hT hT' hU)
  exact contDiffAt_pi.1 key l
end sp
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution {k r : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (T T' : ℝ)
    (hT : 0 < T) (hT' : 0 < T') :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Z : G.Mat (r + 1) => (Matrix.of.symm (secM z' ν' m₀ T T' (Matrix.of Z)) : Mt k r))
      {Z | 0 < gPoly (T * T') (Matrix.of Z)}  := by
  intro Z0 hU
  refine ContDiffAt.contDiffWithinAt ?_
  refine contDiffAt_pi.2 (fun i => contDiffAt_pi.2 (fun j => ?_))
  show ContDiffAt ℝ _ (fun Z : G.Mat (r + 1) => secM z' ν' m₀ T T' (Matrix.of Z) i j) Z0
  unfold PBI.secM
  simp only [Matrix.mul_apply]
  refine ContDiffAt.sum (fun a _ => contDiffAt_const.mul ?_)
  unfold Formalism.FourierDecayAlt.P.Dx2.DF.smat Formalism.FourierDecayAlt.P.Dx2.DF.smap
  simp only [Matrix.of_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine contDiffAt_const.add (ContDiffAt.sum (fun q _ => contDiffAt_const.mul (ContDiffAt.sub ?_ contDiffAt_const)))
  exact Aux.c_Yv T T' Z0 hT hT' hU z' ν' q _

