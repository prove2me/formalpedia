-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_ecLie_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T11:52:28.765634+00:00
-- url     : https://prove2.me/submissions/1a9e2910-d05f-4fba-86cc-0da1ab5e1cfe

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_83.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieListProducts
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open LieListProducts
section EcAux
variable {k r : ℕ}

lemma ec_hinv (k r : ℕ) : (Hpk k r)⁻¹ = Hpk k r :=
  Matrix.inv_eq_left_inv (Formalism.QuantumDeterminants.hpkFacts k r).2.1

lemma ec_inLieW_add (z : Fin (2 * r + k + 1) → ℂ) (X Y : Mx k r) (hX : InLieW k r z X) (hY : InLieW k r z Y) :
    InLieW k r z (X + Y) := by
  obtain ⟨⟨hX1, hX2⟩, hX3⟩ := hX
  obtain ⟨⟨hY1, hY2⟩, hY3⟩ := hY
  refine ⟨⟨?_, fun a ha => ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    linear_combination (norm := module) hX1 + hY1
  · refine ⟨?_, ?_⟩
    · rw [Matrix.add_mulVec, (hX2 a ha).1, (hY2 a ha).1, add_zero]
    · rw [Matrix.add_mulVec, (hX2 a ha).2, (hY2 a ha).2, add_zero]
  · rw [Matrix.add_mulVec, hX3, hY3, add_zero]

lemma ec_inLieW_smul (z : Fin (2 * r + k + 1) → ℂ) (s : ℝ) (X : Mx k r) (hX : InLieW k r z X) :
    InLieW k r z ((s : ℂ) • X) := by
  obtain ⟨⟨hX1, hX2⟩, hX3⟩ := hX
  refine ⟨⟨?_, fun a ha => ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← smul_add, hX1, smul_zero]
  · refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mulVec, (hX2 a ha).1, smul_zero]
    · rw [Matrix.smul_mulVec, (hX2 a ha).2, smul_zero]
  · rw [Matrix.smul_mulVec, hX3, smul_zero]

lemma ec_inLieW_sub (z : Fin (2 * r + k + 1) → ℂ) (X Y : Mx k r) (hX : InLieW k r z X) (hY : InLieW k r z Y) :
    InLieW k r z (X - Y) := by
  have := ec_inLieW_add z X _ hX (ec_inLieW_smul z (-1) Y hY)
  convert this using 1; simp [sub_eq_add_neg]

lemma ec_h1_add (Z Z' : Mx k r) : hpart1 (Hpk k r) (Z + Z') = hpart1 (Hpk k r) Z + hpart1 (Hpk k r) Z' := by
  simp only [hpart1, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]; module

lemma ec_h2_add (Z Z' : Mx k r) : hpart2 (Hpk k r) (Z + Z') = hpart2 (Hpk k r) Z + hpart2 (Hpk k r) Z' := by
  simp only [hpart2, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]; module

lemma ec_star (c : ℂ) : star c = (c.re : ℂ) - c.im * Complex.I := by
  apply Complex.ext <;> simp

lemma ec_h1_smul (c : ℂ) (Z : Mx k r) :
    hpart1 (Hpk k r) (c • Z) = (c.re : ℂ) • hpart1 (Hpk k r) Z + ((-c.im : ℝ) : ℂ) • hpart2 (Hpk k r) Z := by
  simp only [hpart1, hpart2, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, ec_star]
  conv_lhs => rw [← Complex.re_add_im c]
  match_scalars <;> field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma ec_h2_smul (c : ℂ) (Z : Mx k r) :
    hpart2 (Hpk k r) (c • Z) = (c.im : ℂ) • hpart1 (Hpk k r) Z + (c.re : ℂ) • hpart2 (Hpk k r) Z := by
  simp only [hpart1, hpart2, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, ec_star]
  conv_lhs => rw [← Complex.re_add_im c]
  match_scalars <;> field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma ec_star_mul (Z Z' : Mx k r) :
    (Hpk k r)⁻¹ * (Z * Z')ᴴ * Hpk k r = ((Hpk k r)⁻¹ * Z'ᴴ * Hpk k r) * ((Hpk k r)⁻¹ * Zᴴ * Hpk k r) := by
  have hH : Hpk k r * Hpk k r = 1 := (Formalism.QuantumDeterminants.hpkFacts k r).2.1
  rw [ec_hinv, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Hpk k r) (Hpk k r), hH, Matrix.one_mul]

lemma ec_h1_comm (Z Z' : Mx k r) :
    hpart1 (Hpk k r) (Z * Z' - Z' * Z) =
      (hpart1 (Hpk k r) Z * hpart1 (Hpk k r) Z' - hpart1 (Hpk k r) Z' * hpart1 (Hpk k r) Z) -
      (hpart2 (Hpk k r) Z * hpart2 (Hpk k r) Z' - hpart2 (Hpk k r) Z' * hpart2 (Hpk k r) Z) := by
  simp only [hpart1, hpart2, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, ec_star_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  match_scalars <;> field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma ec_h2_comm (Z Z' : Mx k r) :
    hpart2 (Hpk k r) (Z * Z' - Z' * Z) =
      (hpart1 (Hpk k r) Z * hpart2 (Hpk k r) Z' - hpart2 (Hpk k r) Z' * hpart1 (Hpk k r) Z) +
      (hpart2 (Hpk k r) Z * hpart1 (Hpk k r) Z' - hpart1 (Hpk k r) Z' * hpart2 (Hpk k r) Z) := by
  simp only [hpart1, hpart2, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, ec_star_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  match_scalars <;> field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end EcAux
theorem solution : Qr.DOpLin → Qr.DOpBracket → Qr.EcLie := by
  intro hL hB W _ _ _ k r z π hπ Z Z' hZ hZ'
  have dadd : ∀ X Y, InLieW k r z X → InLieW k r z Y → dOp π (X + Y) = dOp π X + dOp π Y :=
    fun X Y hX hY => (hL W k r z π hπ X Y hX hY).1
  have dsm : ∀ (s : ℝ) X, InLieW k r z X → dOp π ((s : ℂ) • X) = s • dOp π X :=
    fun s X hX => (hL W k r z π hπ X X hX hX).2 s
  have dsub : ∀ X Y, InLieW k r z X → InLieW k r z Y → dOp π (X - Y) = dOp π X - dOp π Y := by
    intro X Y hX hY
    have h := dadd X _ hX (ec_inLieW_smul z (-1) Y hY)
    rw [dsm (-1) Y hY] at h
    have e : X + ((-1 : ℝ) : ℂ) • Y = X - Y := by simp [sub_eq_add_neg]
    rw [e] at h; rw [h]; simp [sub_eq_add_neg]
  have dbr : ∀ X Y, InLieW k r z X → InLieW k r z Y →
      InLieW k r z (X * Y - Y * X) ∧ dOp π (X * Y - Y * X) = (dOp π X).comp (dOp π Y) - (dOp π Y).comp (dOp π X) :=
    fun X Y hX hY => hB W k r z π hπ X Y hX hY
  obtain ⟨hA, hBz⟩ := hZ
  obtain ⟨hA', hB'⟩ := hZ'
  refine ⟨⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨by rw [ec_h1_add]; exact ec_inLieW_add z _ _ hA hA', by rw [ec_h2_add]; exact ec_inLieW_add z _ _ hBz hB'⟩
  · simp only [ecOp]; rw [ec_h1_add, ec_h2_add, dadd _ _ hA hA', dadd _ _ hBz hB']; module
  · refine ⟨?_, ?_⟩
    · rw [ec_h1_smul]; exact ec_inLieW_add z _ _ (ec_inLieW_smul z _ _ hA) (ec_inLieW_smul z _ _ hBz)
    · rw [ec_h2_smul]; exact ec_inLieW_add z _ _ (ec_inLieW_smul z _ _ hA) (ec_inLieW_smul z _ _ hBz)
  · simp only [ecOp]
    rw [ec_h1_smul, ec_h2_smul, dadd _ _ (ec_inLieW_smul z _ _ hA) (ec_inLieW_smul z _ _ hBz),
      dadd _ _ (ec_inLieW_smul z _ _ hA) (ec_inLieW_smul z _ _ hBz),
      dsm _ _ hA, dsm _ _ hBz, dsm _ _ hA, dsm _ _ hBz]
    conv_rhs => rw [← Complex.re_add_im c]
    simp only [← Complex.coe_smul]
    match_scalars <;> push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · refine ⟨?_, ?_⟩
    · rw [ec_h1_comm]
      exact ec_inLieW_sub z _ _ (dbr _ _ hA hA').1 (dbr _ _ hBz hB').1
    · rw [ec_h2_comm]
      exact ec_inLieW_add z _ _ (dbr _ _ hA hB').1 (dbr _ _ hBz hA').1
  · simp only [ecOp]
    rw [ec_h1_comm, ec_h2_comm, dsub _ _ (dbr _ _ hA hA').1 (dbr _ _ hBz hB').1,
      dadd _ _ (dbr _ _ hA hB').1 (dbr _ _ hBz hA').1,
      (dbr _ _ hA hA').2, (dbr _ _ hBz hB').2, (dbr _ _ hA hB').2, (dbr _ _ hBz hA').2]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

