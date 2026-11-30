-- Prove2me | Theorems.hex_3a.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLinear_proof_3a734aff306f
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcLinear_proof_3a734aff306f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:33.930003+00:00
-- url     : https://prove2.me/theorems/3ad04de2-2137-46f6-b2ab-4c917c3edba4
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Linear proof 3a734aff306f: P2 M Ground Theory Heights  Heights Dual Stacked Exc Linear proof 3a734aff306f
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Linear proof 3a734aff306f construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Linear proof 3a734aff306f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinear.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinear.lean#L51-L59

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_e2.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinear
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_3d.hex_49.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegree_proof_50aef93bcde5
import Theorems.hex_b4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_DualTopLatticeChange_proof_2b8c651b3054
import Theorems.hex_aa.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexDet_proof_45e3ad0c112c
import Theorems.hex_45.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexTrans_proof_111d4bda05c6
import Theorems.hex_03.hex_91.Thm_P2M_GroundTheory_Heights__Heights_LinesIdealLatticeFG_proof_67d24ec7f127
import Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_LinesIsLattice_proof_02d454bfaf2d
import Theorems.hex_0a.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LinesLatticeBasis_proof_e1dc639893aa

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
noncomputable section
open StackedExceptionalLinearForms

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcLinear_proof_3a734aff306f (hEx : DualStackedExcResidueExists.Statement)
    (hBase : DualStackedExcBaseLe.Statement) (hLe : DualStackedExcLinPrimeLe.Statement) :
    DualStackedExcLinear.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcLinear».«proof» := P2M_GroundTheory_Heights__Heights_DualStackedExcLinear_proof_3a734aff306f
