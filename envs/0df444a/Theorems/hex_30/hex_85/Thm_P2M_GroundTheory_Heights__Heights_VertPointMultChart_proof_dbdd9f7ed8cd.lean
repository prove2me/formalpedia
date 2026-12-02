-- Prove2me | Theorems.hex_30.hex_85.Thm_P2M_GroundTheory_Heights__Heights_VertPointMultChart_proof_dbdd9f7ed8cd
-- name    : P2M_GroundTheory_Heights__Heights_VertPointMultChart_proof_dbdd9f7ed8cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:16.041992+00:00
-- url     : https://prove2.me/theorems/30852e8d-7bd6-5b06-ab29-e30dc659ab8d
-- title:
--   P2 M Ground Theory Heights  Heights Vert Point Mult Chart proof dbdd9f7ed8cd: P2 M Ground Theory Heights  Heights Vert Point Mult Chart proof dbdd9f7ed8cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Vert Point Mult Chart proof dbdd9f7ed8cd construction uses the P2 M Ground Theory Heights  Heights Vert Point Mult Chart proof dbdd9f7ed8cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointMultChart.lean#L64-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointMultChart.lean#L64-L181

import Mathlib
import Definitions.hex_0d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointNagata
import Definitions.hex_4f.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointResidue
import Definitions.hex_ce.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointMultChart
import Theorems.hex_d9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_proof_05d5e0e5668e
import Theorems.hex_b3.hex_52.Thm_P2M_GroundTheory_Heights__Heights_VertPointResidue_proof_3764712db9ff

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open VerticalPointMultiplicityChart

theorem P2M_GroundTheory_Heights__Heights_VertPointMultChart_proof_dbdd9f7ed8cd (hCh : VertPointChart.Statement) (hN : VertPointNagata.Statement) :
    VertPointMultChart.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VertPointMultChart».«proof» := P2M_GroundTheory_Heights__Heights_VertPointMultChart_proof_dbdd9f7ed8cd
