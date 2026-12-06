-- Prove2me | Theorems.hex_0d.hex_c5.Thm_P2M_GlobalTheory_LatDetDeg_vAdd_mul__fdf4ba82df36
-- name    : P2M_GlobalTheory_LatDetDeg_vAdd_mul__fdf4ba82df36
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:43.270272+00:00
-- url     : https://prove2.me/theorems/0dc55d82-7f88-597d-aed3-741af387fbfb
-- title:
--   P2 M Global Theory Lat Det Deg v Add mul  fdf4ba82df36: P2 M Global Theory Lat Det Deg v Add mul  fdf4ba82df36
-- statement:
--   The P2 M Global Theory Lat Det Deg v Add mul  fdf4ba82df36 construction uses the P2 M Global Theory Lat Det Deg v Add mul  fdf4ba82df36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L161-L165

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Theorems.hex_54.hex_0d.Thm_P2M_Formalism_MainNotions_Gaps_SizeBoundsAlt_vAdd_mul__db213e385801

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

theorem P2M_GlobalTheory_LatDetDeg_vAdd_mul__fdf4ba82df36 (𝔓 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd 𝔓 (x * y) = vAdd 𝔓 x + vAdd 𝔓 y := by sorry

alias «GlobalTheory».«LatDetDeg».«vAdd_mul'» := P2M_GlobalTheory_LatDetDeg_vAdd_mul__fdf4ba82df36
