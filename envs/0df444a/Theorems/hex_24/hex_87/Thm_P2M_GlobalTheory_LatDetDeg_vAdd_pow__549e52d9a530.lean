-- Prove2me | Theorems.hex_24.hex_87.Thm_P2M_GlobalTheory_LatDetDeg_vAdd_pow__549e52d9a530
-- name    : P2M_GlobalTheory_LatDetDeg_vAdd_pow__549e52d9a530
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:02.645744+00:00
-- url     : https://prove2.me/theorems/24878975-6ed5-5625-81d3-b4f34fe6ef4d
-- title:
--   P2 M Global Theory Lat Det Deg v Add pow  549e52d9a530: P2 M Global Theory Lat Det Deg v Add pow  549e52d9a530
-- statement:
--   The P2 M Global Theory Lat Det Deg v Add pow  549e52d9a530 construction uses the P2 M Global Theory Lat Det Deg v Add pow  549e52d9a530 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L167-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L167-L173

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Theorems.hex_d4.hex_b1.Thm_P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_pow__fc99d55bb71f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatDetDeg
open NumberField IsDedekindDomain Module Formalism.BasicNotions GlobalTheory.FlatLine
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GlobalTheory_LatDetDeg_vAdd_pow__549e52d9a530 (𝔓 : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (k : ℕ) :
    vAdd 𝔓 (x ^ k) = k * vAdd 𝔓 x := by sorry

alias «GlobalTheory».«LatDetDeg».«vAdd_pow'» := P2M_GlobalTheory_LatDetDeg_vAdd_pow__549e52d9a530
