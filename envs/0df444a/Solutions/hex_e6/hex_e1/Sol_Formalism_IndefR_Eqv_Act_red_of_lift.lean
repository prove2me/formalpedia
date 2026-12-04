-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.red_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:24.510513+00:00
-- url     : https://prove2.me/submissions/79783fd7-4f66-4ea8-ab06-470d07f99714

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie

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
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution (hred : R.grp_red_R) (t : T) (g : G) {κ0 : GA D D.sp.X'}
    (hκ0 : IsLevelLift D.sp.X' R.βX (R.datXt t) (R.eG g) κ0) :
    (R.B.R t).act_tie.red (⟨_, mem_Q_of_lift R t g hκ0⟩ : (levEnv D.sp.X' R.βX (R.datXt t)).Q) = g := by
  apply R.eG.injective
  rw [hred t ⟨_, mem_Q_of_lift R t g hκ0⟩]
  exact hκ0.2.2
end Formalism.IndefR.Eqv.Act
