-- Prove2me | solution 1 for GlobalTheory.FockInj.fockScale_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:55.60531+00:00
-- url     : https://prove2.me/submissions/71329296-933f-4a7f-938e-154f09f1c346

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockInj
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {P P' : D.what₂.Tau → SPar} (M : DSModel S P) (M' : DSModel T P')
namespace GlobalTheory.FockInj
theorem _root_.solution (τ : D.what₂.Tau) : (fockScale D τ : ℂ) ≠ 0 := by
  have h : 0 < ‖tauE D τ D.host.xi0‖ := norm_pos_iff.2 ((map_ne_zero (tauE D τ)).2 (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D))
  refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
  unfold fockScale
  positivity
end GlobalTheory.FockInj
