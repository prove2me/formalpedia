-- Prove2me | Theorems.hex_19.hex_1a.Thm_GlobalTheory_LatDetDeg_det_ne_zero_of_comb
-- name    : GlobalTheory.LatDetDeg.det_ne_zero_of_comb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:13.69448+00:00
-- url     : https://prove2.me/theorems/191a0534-81ef-5969-827d-320d45ea3e0f
-- title:
--   Lat Det Deg: det ne zero of comb
-- statement:
--   The Lat Det Deg construction uses the det ne zero of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDeterminantLineTwoHermitianLattices.lean#L27-L40

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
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

theorem GlobalTheory.LatDetDeg.det_ne_zero_of_comb {m : ℕ} {u b : Fin m → Fin n → K} (hu : LinearIndependent K u)
    {M : Matrix (Fin m) (Fin m) K} (hM : ∀ i, u i = ∑ j, M i j • b j) : M.det ≠ 0 := by sorry
