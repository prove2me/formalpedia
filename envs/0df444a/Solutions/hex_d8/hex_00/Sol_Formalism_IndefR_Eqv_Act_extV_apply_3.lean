-- Prove2me | solution 3 for Formalism.IndefR.Eqv.Act.extV_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:07.987615+00:00
-- url     : https://prove2.me/submissions/75e0afc4-ad20-43ac-a283-cea3ff713325

import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
import Definitions.hex_b6.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqUnit
import Definitions.hex_2a.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqThF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
theorem solution (i : Fin D.R.m) (t : T) (y : (R.HV i t).H) (h : GA D (Vc D i)) :
    R.extV i t y h = (R.cV i).ext ((R.HV i t).e y) h := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold R.extV; try unfold R.cV; try unfold ext; first | rfl | simp_all | ring | omega | grind | aesop)
