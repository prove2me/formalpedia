-- Prove2me | solution 1 for GlobalTheory.StdFrameCong.one_sub_signAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:14:30.360297+00:00
-- url     : https://prove2.me/submissions/678e57de-2066-4a83-aa36-8cf0a3f7ac07

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_46.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.StdFrameCong
open ReciprocityTheory.Aut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution {A : Type} [Ring A] (j : Fin n) : (1 : Matrix (Fin n) (Fin n) A) - signAt j = single j j 2 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · subst haj; simp [signAt]; norm_num
    · simp [signAt, haj, Matrix.single_apply]
      intro h; exact absurd h.symm haj
  · simp [signAt, hab, Matrix.single_apply, Matrix.one_apply]
    intros; simp_all
