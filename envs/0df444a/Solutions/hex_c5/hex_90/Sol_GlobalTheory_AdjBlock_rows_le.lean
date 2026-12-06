-- Prove2me | solution 1 for GlobalTheory.AdjBlock.rows_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:26:00.367236+00:00
-- url     : https://prove2.me/submissions/4e86de89-607d-48aa-88cb-e44af7997a77

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
import Theorems.hex_9e.hex_0f.Thm_GlobalTheory_AdjBlock_model_good
import Theorems.hex_8d.hex_32.Thm_GlobalTheory_AdjBlock_proj_rows
import Theorems.hex_c1.hex_b7.Thm_GlobalTheory_AdjBlock_r_eq
import Theorems.hex_24.hex_8e.Thm_GlobalTheory_AdjBlock_side_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R} {F : Face D A}
theorem solution {s : ℕ} (hC : R.Char F) (hOk : A.fam.Ok s) (hT : HeckeOps R) (hR : HeckeUpRows R)
    (hG : LiftsEquivariant R) (t : T) :
    (LinearMap.range (LinearMap.adjoint (R.Th t))).comap (R.jX t) ≤ (A.fam.R t).ZHg A.X := by
  have hrk : (Yc D 0).rank = A.r := by
    rw [D.sp.Y_rank _ (min_le_right _ _), r_eq hC]
    simp [Ranks.rankY]
  have hn : (A.fam.R t).n = (Yc D 0).rank + (A.fam.R t).bl.length * (A.fam.R t).t := by
    rw [hrk]
    exact congrArg (fun k => A.r + k * A.t) List.length_ofFn.symm
  exact le_inf
    (side_le (R.B.R t) (R.HX t) (hC.models.HX t) (hC.models.jX t) (hOk.what₂ t).comm (hOk.what₂ t).split (q := A.q)
      (hOk.what₂ t).q_pos R.B.rankR hn (hC.fam.degR t) (hT.1 t) (R.Th t) _ (hR t))
    (model_good (W := R.cX.W) (ι := Bridge.ratF D.sp.X') (ρ := R.cX.coef.ρ) (J := (levEnv _ R.βX (R.datXt t)).J)
      (χ := (levEnv _ R.βX (R.datXt t)).χ) (R.B.R t).pres (R.HX t) (hC.models.HX t) (hC.models.jX t) (hOk.what₂ t).act hOk.irr R.gE (hG.1 t)
      fun y => proj_rows hC _)
