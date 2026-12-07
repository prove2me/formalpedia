-- Prove2me | Theorems.hex_0b.hex_c4.Thm_GlobalTheory_NormRatio_fockSum_ne_zero
-- name    : GlobalTheory.NormRatio.fockSum_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:59.978409+00:00
-- url     : https://prove2.me/theorems/0bc4ba86-c981-597f-9336-1f2d03b90ccb
-- title:
--   Norm Ratio: fock Sum ne zero
-- statement:
--   The Norm Ratio construction uses the fock Sum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockIpSelfRePos.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockIpSelfRePos.lean#L21-L30

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_db.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenKLeFockStab
import Definitions.hex_18.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockIpSelfRePos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum GlobalTheory.NormRatio
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormRatio

theorem GlobalTheory.NormRatio.fockSum_ne_zero : ∀ (D : D7) (a d : ℕ) (n : D.what₂.Tau → ℕ), a ≤ d → fockSum D a d n ≠ 0 := by sorry
