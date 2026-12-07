-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.continuous_psiFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:16:38.962389+00:00
-- url     : https://prove2.me/submissions/11373aed-0f57-4de2-888e-af53bda62d14

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_87.hex_5a.Thm_GlobalTheory_Unf_EvalCont_Tame_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_RealWeil_continuous_mt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalCont
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
namespace GlobalTheory.Unf.EvalCont
theorem _root_.solution (hψ : Continuous ψ) {T T₀ : HSp D} (d : HypDec T T₀ ρ) : Continuous (psiFlag ψ d) := by
  have ht : Continuous (Algebra.trace (AF D.host.F) (AE D)) := IsModuleTopology.continuous_of_linearMap _
  have hb : Continuous (blockX d) := continuous_const.matrix_mul ((continuous_mt T).matrix_mul continuous_const)
  refine hψ.comp (ht.comp (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_))
  split_ifs
  · exact hb.matrix_elem i j
  · exact continuous_const
end GlobalTheory.Unf.EvalCont
