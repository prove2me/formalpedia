-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Four.D_Pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T04:48:57.228618+00:00
-- url     : https://prove2.me/submissions/36a68c53-da25-454d-9cf9-c55b8aa0b0c9

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_a0.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceEqZeroOfQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoxInvariantSnd
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharConductorIntegersContinuousNeOneStatement
import Definitions.hex_ab.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_DistribHaarCharAdU
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_ec.hex_3e.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_D_E
import Theorems.hex_47.hex_69.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_G_det
import Theorems.hex_40.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_G_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {τ Z}
variable (τ Z)
variable {τ Z}
namespace PositivityTheory.RgUd.TP.Nil.Four
theorem _root_.solution (h : Hyp τ Z) (x : Matrix (Fin n) (Fin n) k) : D τ Z (Pr τ Z x) = D τ Z x := by
  rw [Pr, D_E, mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit (G_det h)), one_mulVec]
end PositivityTheory.RgUd.TP.Nil.Four
