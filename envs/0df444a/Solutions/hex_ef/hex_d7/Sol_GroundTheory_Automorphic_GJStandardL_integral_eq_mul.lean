-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.integral_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:22.542424+00:00
-- url     : https://prove2.me/submissions/878b279a-7e5e-4824-bb9a-04dd0043eb25

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_bd.hex_aa.Thm_GroundTheory_Automorphic_GJStandardL_map_prodEquiv_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    (μi : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μi.IsHaarMeasure]
    (A : AdelicGLn.InfiniteAdelicGL K n → ℂ) (B : AdelicGLn.FiniteAdelicGL K n → ℂ) :
    ∫ g, A (archComp K n g) * B (finComp K n g) ∂ν =
      ((prodConst ν μi : ℝ) : ℂ) * ((∫ x, A x ∂μi) * ∫ y, B y ∂Measure.haar) := by
  set me := (AdelicGLn.prodEquiv K n).toHomeomorph.toMeasurableEquiv
  have h1 : ∫ g, A (archComp K n g) * B (finComp K n g) ∂ν = ∫ p, A p.1 * B p.2 ∂(ν.map me) := by
    rw [integral_map_equiv me (fun p ↦ A p.1 * B p.2)]
    rfl
  have hme : ν.map me = ν.map (AdelicGLn.prodEquiv K n) := rfl
  rw [h1, hme, map_prodEquiv_eq ν μi, integral_smul_nnreal_measure, integral_prod_mul, NNReal.smul_def,
    Complex.real_smul]
