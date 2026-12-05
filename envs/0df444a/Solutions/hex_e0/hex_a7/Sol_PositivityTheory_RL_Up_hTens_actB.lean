-- Prove2me | solution 1 for PositivityTheory.RL.Up.hTens_actB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:08:01.261937+00:00
-- url     : https://prove2.me/submissions/7fb059e9-8c23-4301-8cb9-e8ebde5a5760

import Mathlib
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Theorems.hex_63.hex_f7.Thm_PositivityTheory_RL_Up_hTens_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β : Type} [Fintype α] [Fintype β]
theorem solution [DecidableEq β] (JA : Matrix α α E) (JB : Matrix β β E) (g : UG c JB) (x y : Matrix α β E) :
    hTens c JA JB (actB c g x) (actB c g y) = hTens c JA JB x y := by
  have hg : ((g : GL β E) : Matrix β β E)ᵀ * JB * ((g : GL β E) : Matrix β β E).map c = JB := g.2
  rw [hTens_eq, hTens_eq]
  have : actB c g x * JB * ((actB c g y).map c)ᵀ = x * JB * (y.map c)ᵀ := by
    unfold actB
    rw [show (y * ((g : GL β E) : Matrix β β E)ᵀ).map c = y.map c * (((g : GL β E) : Matrix β β E)ᵀ).map c from
      Matrix.map_mul (f := c.toRingHom), Matrix.transpose_mul, Matrix.transpose_map, Matrix.transpose_transpose]
    conv_rhs => rw [← hg]
    simp only [Matrix.mul_assoc]
  rw [this]
