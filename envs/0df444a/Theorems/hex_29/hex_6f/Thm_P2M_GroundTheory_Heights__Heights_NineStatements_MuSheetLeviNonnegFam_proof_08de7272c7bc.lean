-- Prove2me | Theorems.hex_29.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuSheetLeviNonnegFam_proof_08de7272c7bc
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuSheetLeviNonnegFam_proof_08de7272c7bc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:28:31.221787+00:00
-- url     : https://prove2.me/theorems/296f0230-896a-4d1e-8f3f-a5e8512c76ba
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Sheet Levi Nonneg Fam proof 08de7272c7bc: P2 M Ground Theory Heights  Heights Nine Statements Mu Sheet Levi Nonneg Fam proof 08de7272c7bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Sheet Levi Nonneg Fam proof 08de7272c7bc construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Sheet Levi Nonneg Fam proof 08de7272c7bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuSheetLeviNonnegFam.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuSheetLeviNonnegFam.lean#L13-L49

import Mathlib
import Definitions.hex_5e.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StMuSheetLeviNonnegFam
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg
import Definitions.hex_80.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuSheetLeviNonnegFam
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_1c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuSheetLeviNonneg_proof_30139c7232ad
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.A (coordDiv)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuSheetLeviNonnegFam_proof_08de7272c7bc (hH : SheetChartHolo.Statement) (hR : RefAlongSheet.Statement) :
    MuSheetLeviNonnegFam.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuSheetLeviNonnegFam».«proof» := P2M_GroundTheory_Heights__Heights_NineStatements_MuSheetLeviNonnegFam_proof_08de7272c7bc
