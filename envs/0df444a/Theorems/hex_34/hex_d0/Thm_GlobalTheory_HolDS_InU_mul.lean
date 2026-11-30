-- Prove2me | Theorems.hex_34.hex_d0.Thm_GlobalTheory_HolDS_InU_mul
-- name    : GlobalTheory.HolDS.InU.mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:11:51.759822+00:00
-- url     : https://prove2.me/theorems/34d06e19-022a-50f9-a633-713061e9aa33
-- title:
--   In U: mul
-- statement:
--   The In U construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L93-L97

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}

theorem GlobalTheory.HolDS.InU.mul {x y : Mat p q} (hx : InU x) (hy : InU y) : InU (x * y) := by sorry
