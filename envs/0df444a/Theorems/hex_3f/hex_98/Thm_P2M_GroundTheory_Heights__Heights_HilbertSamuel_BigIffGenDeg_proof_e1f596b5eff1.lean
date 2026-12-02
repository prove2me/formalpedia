-- Prove2me | Theorems.hex_3f.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_proof_e1f596b5eff1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_proof_e1f596b5eff1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:32.993288+00:00
-- url     : https://prove2.me/theorems/3f980e4e-115a-5117-9fc5-32bc115b457c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg proof e1f596b5eff1: P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg proof e1f596b5eff1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg proof e1f596b5eff1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Big Iff Gen Deg proof e1f596b5eff1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean#L34-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBigIffGenDeg.lean#L34-L121

import Mathlib
import Definitions.hex_56.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBigIffGenDeg
import Definitions.hex_d6.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatRank
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
import Theorems.hex_af.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_proof_b67838553dfb
import Theorems.hex_b1.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbEq_proof_db68670721ab
import Theorems.hex_5a.hex_52.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbUnitary_proof_8be33862c49f
import Theorems.hex_e0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FSInv_ChartIndep_proof_729208691835
import Theorems.hex_a6.hex_10.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Definite_proof_2714b0b78746
import Theorems.hex_31.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_proof_3d1e0087f289
import Theorems.hex_e1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FSInv_InnerSelf_proof_450b3575adbd
import Theorems.hex_09.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FSInv_LinChange_proof_367ed48aece5
import Theorems.hex_33.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Orth_proof_6e24825ca27c
import Theorems.hex_c9.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FSInv_PairMk_proof_6fa8d3591794
import Theorems.hex_33.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Parseval_proof_7870fd4f335f
import Theorems.hex_2a.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Radial_proof_ff182e738d32
import Theorems.hex_cc.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Sesq_proof_5b1dd4e5fcc4
import Theorems.hex_c7.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_proof_06b1ae541b9d
import Theorems.hex_f2.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KodairaSection_proof_9228204bf4b3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BigIffGenDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_proof_e1f596b5eff1 (hN : NefOnGenericOfSemipos.Statement)
    (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement)
    (hL : SectionLatticeFinite.Statement) (hR : ChartLatRank.Statement)
    (hA : NefSectionsAsymptotic.Statement) : BigIffGenDeg.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BigIffGenDeg».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_proof_e1f596b5eff1
