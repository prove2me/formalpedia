-- Prove2me | Theorems.hex_29.hex_04.Thm_GlobalTheory_SqTop_OneSqProof_wt_at
-- name    : GlobalTheory.SqTop.OneSqProof.wt_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:43:42.169247+00:00
-- url     : https://prove2.me/theorems/2904aa3a-89e3-539d-a242-28356f6d747c
-- title:
--   One Sq Proof: wt at
-- statement:
--   The One Sq Proof construction uses the wt at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSqStOfClaims.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneSqStOfClaims.lean#L77-L93

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Definitions.hex_53.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompLeSumOfInjOn
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRatios
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StepRatioAbsVwProd
import Definitions.hex_67.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LocalArcIntegralityOfCmNormalisedTrivialisation
import Definitions.hex_14.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSqStOfClaims
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw)
noncomputable section
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.OneSqProof

theorem GlobalTheory.SqTop.OneSqProof.wt_at {K : Type} [Field K] [NumberField K] [StarRing K] (w : Formalism.PairingDivisionLocalBalance.Pl K) {S : Finset ℕ} {c : ℕ → ℝ} {l : ℕ}
    (hS : ∀ l' ∈ S, l'.Prime) (hl : l.Prime) (hw : (l : 𝓞 K) ∈ w.asIdeal) (hc : l ∉ S → c l = 0) :
    Formalism.PairingDivisionLocalBalance.wt S c w = c l * (vw w (l : K) : ℝ) := by sorry
