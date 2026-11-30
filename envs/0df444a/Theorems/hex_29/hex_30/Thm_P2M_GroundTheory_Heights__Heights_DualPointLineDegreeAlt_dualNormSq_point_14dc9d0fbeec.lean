-- Prove2me | Theorems.hex_29.hex_30.Thm_P2M_GroundTheory_Heights__Heights_DualPointLineDegreeAlt_dualNormSq_point_14dc9d0fbeec
-- name    : P2M_GroundTheory_Heights__Heights_DualPointLineDegreeAlt_dualNormSq_point_14dc9d0fbeec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:08.879459+00:00
-- url     : https://prove2.me/theorems/29302016-c53e-4945-b588-c399a1b9f333
-- title:
--   P2 M Ground Theory Heights  Heights Dual Point Line Degree Alt dual Norm Sq point 14dc9d0fbeec: P2 M Ground Theory Heights  Heights Dual Point Line Degree Alt dual Norm Sq point 14dc9d0fbeec
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Point Line Degree Alt dual Norm Sq point 14dc9d0fbeec construction uses the P2 M Ground Theory Heights  Heights Dual Point Line Degree Alt dual Norm Sq point 14dc9d0fbeec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualPointLineDegree.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualPointLineDegree.lean#L44-L67

import Mathlib
import Definitions.hex_9a.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsLineDegreeDual
import Definitions.hex_3d.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_IsArithVarBotDualBlocksUnit
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_e9.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPointLineDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial Matrix NumberField
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.DualPointLineDegreeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F : HermLattice K i} {T : Type} {K' : Type} [Field K'] [NumberField K'] [Algebra K K']

theorem P2M_GroundTheory_Heights__Heights_DualPointLineDegreeAlt_dualNormSq_point_14dc9d0fbeec (b : Module.Basis T ℤ (dualLattice F))
    (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b))) (v : Fin i → K') (σ' : K' →+* ℂ) :
    dualNormSq b hb (fun t => σ' (dualPointCoord b v ⟨(), t⟩)) =
      (gramAt (F.metric (σ'.comp (algebraMap K K'))) σ' (fun _ : Fin 1 => v)).det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualPointLineDegreeAlt».«dualNormSq_point» := P2M_GroundTheory_Heights__Heights_DualPointLineDegreeAlt_dualNormSq_point_14dc9d0fbeec
