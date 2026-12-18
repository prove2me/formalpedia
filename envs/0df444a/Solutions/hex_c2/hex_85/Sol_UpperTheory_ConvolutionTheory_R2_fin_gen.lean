-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.fin_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:13:27.604414+00:00
-- url     : https://prove2.me/submissions/298590ec-b797-479b-847d-46a114c8d102

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Theorems.hex_e8.hex_31.Thm_UpperTheory_ConvolutionTheory_R2_idem_gen
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_43.hex_64.Thm_UpperTheory_ConvolutionTheory_R2_eInf_idem
import Theorems.hex_e3.hex_4e.Thm_UpperTheory_ConvolutionTheory_R2_eInf_mul
import Theorems.hex_2b.hex_44.Thm_UpperTheory_ConvolutionTheory_R2_one_sub_eInf_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution (H : Subgroup (G1 F)) (hn : ∀ b : A F, b.1 = 0 → nU b ∈ H) (hl : ∀ b : A F, b.1 = 0 → nL b ∈ H)
    (g : G1 F) (hg : InfOne g) : g ∈ H :=
  idem_gen (1 - eInf F) (by linear_combination eInf_idem (F := F)) H (fun b => hn _ (congrArg Prod.fst (one_sub_eInf_mul b)))
    (fun b => hl _ (congrArg Prod.fst (one_sub_eInf_mul b))) g fun i j => by
      rw [sub_sub_cancel]
      exact (eInf_mul _).trans ((congrArg (fun x => Prod.mk x 0) (hg i j)).trans (eInf_mul _).symm)
end UpperTheory.ConvolutionTheory.R2
