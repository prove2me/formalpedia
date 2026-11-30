-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QLScale.map_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:53.05641+00:00
-- url     : https://prove2.me/submissions/d568c1eb-5f77-4b63-bec4-0a9b1e8e8feb

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_35.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CartanDecompositionGeneralLinearStatement
import Definitions.hex_e6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDetStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_4a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslate
import Theorems.hex_14.hex_c7.Thm_GlobalTheory_CompanionTheory_QLScale_mul_intMat
import Theorems.hex_af.hex_5d.Thm_GlobalTheory_CompanionTheory_QLScale_map_eq_smul
import Theorems.hex_73.hex_32.Thm_GlobalTheory_CompanionTheory_QLScale_mem_stab
import Theorems.hex_40.hex_cb.Thm_GlobalTheory_CompanionTheory_QLScale_glint_mem_stab
import Theorems.hex_90.hex_86.Thm_GlobalTheory_CompanionTheory_QLScale_diag_mem_stab
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_56.Thm_GlobalTheory_T_cartan_decomposition_generalLinear
import Theorems.hex_1c.hex_31.Thm_GlobalTheory_T_matrix_additive_haar_normalized
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QLScale
open scoped ENNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.QLScale
theorem _root_.solution (hLF : LF O ϖ nrm q) (n m : ℕ) (dx : Measure (Matrix (Fin n) (Fin m) F))
    (hinv : dx.IsAddLeftInvariant) (h1 : dx (intMat O n m) = 1) :
    (∀ g : GL (Fin m) F, Measure.map (fun x : Matrix (Fin n) (Fin m) F =>
        x * (g : Matrix (Fin m) (Fin m) F)) dx =
      ENNReal.ofReal ((nrm (g : Matrix (Fin m) (Fin m) F).det)⁻¹ ^ n) • dx) ∧
    (∀ k ∈ GLint O n, Measure.map (fun x : Matrix (Fin n) (Fin m) F =>
        (k : Matrix (Fin n) (Fin n) F) * x) dx = dx) := by
  haveI : BorelSpace (Matrix (Fin n) (Fin m) F) := (GlobalTheory.T.matrix_additive_haar_normalized hLF n m).1
  refine ⟨fun g => ?_, fun k hk => ?_⟩
  · obtain ⟨k₁, hk₁, k₂, hk₂, e, d, hd, rfl⟩ := GlobalTheory.T.cartan_decomposition_generalLinear hLF m g
    have hdd : d = dg (fun i => (Units.mk0 ϖ hLF.ne) ^ e i) := by
      apply Units.ext
      rw [hd]
      change _ = Matrix.diagonal fun i => ((((Units.mk0 ϖ hLF.ne) ^ e i : Fˣ)) : F)
      congr 1
      funext i
      simp
    have hmem : k₁ * d * k₂ ∈ stab nrm dx := by
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (glint_mem_stab hLF hinv h1 hk₁) ?_)
        (glint_mem_stab hLF hinv h1 hk₂)
      rw [hdd]
      exact diag_mem_stab hLF hinv h1 e
    exact mem_stab.1 hmem
  · have hk' : IsInt O (k : Matrix (Fin n) (Fin n) F) ∧
        IsInt O ((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := hk
    have h := map_eq_smul hLF hinv h1 (leftMul m k)
    have hpre : (leftMul m k : Matrix (Fin n) (Fin m) F → _) ⁻¹' intMat O n m = intMat O n m := by
      ext x
      change (k : Matrix (Fin n) (Fin n) F) * x ∈ intMat O n m ↔ x ∈ intMat O n m
      constructor
      · intro hx
        have h2 := mul_intMat hk'.2 hx
        rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at h2
      · intro hx
        exact mul_intMat hk'.1 hx
    rw [hpre, h1, one_smul] at h
    exact h
end GlobalTheory.CompanionTheory.QLScale
