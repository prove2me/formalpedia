-- Prove2me | Theorems.hex_46.hex_3a.Thm_GlobalTheory_LogDR_StabTheta_smul_mem_spanForms
-- name    : GlobalTheory.LogDR.StabTheta.smul_mem_spanForms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:34.022936+00:00
-- url     : https://prove2.me/theorems/463a1a5a-cee6-5a39-a83e-909d301d63c5
-- title:
--   Stab Theta: smul mem span Forms
-- statement:
--   The Stab Theta construction uses the smul mem span Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L8-L20

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_55.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerContractionChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabTheta
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.StabTheta.smul_mem_spanForms (M M' : Set K) (H : Set Ω[K⁄ℤ]) (a : ℕ) (c : K)
    (h : ∀ m ∈ M, c * m ∈ M') {η : abelian₂ K} (hη : η ∈ spanForms M H a) :
    c • η ∈ spanForms M' H a := by sorry
