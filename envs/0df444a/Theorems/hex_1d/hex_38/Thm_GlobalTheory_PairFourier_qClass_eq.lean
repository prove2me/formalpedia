-- Prove2me | Theorems.hex_1d.hex_38.Thm_GlobalTheory_PairFourier_qClass_eq
-- name    : GlobalTheory.PairFourier.qClass_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:47:58.456392+00:00
-- url     : https://prove2.me/theorems/1d380cc7-e12f-51cd-9a02-a9731ddf691d
-- title:
--   Pair Fourier: q Class eq
-- statement:
--   The Pair Fourier construction uses the q Class eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumNatCastEq.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumNatCastEq.lean#L75-L82

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumNatCastEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped nonZeroDivisors
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.PairFourier
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]

theorem GlobalTheory.PairFourier.qClass_eq (𝔞 𝔟 : Frac F) (k : ℕ) (z : Emb F → ℂ) (c : Quotient (qRel 𝔞 𝔟)) :
    qClass 𝔞 𝔟 k z c = (pairCoef 𝔞 𝔟 k c : ℂ) * GlobalTheory.RealMult.qPower ((pairPt 𝔞 𝔟 c : F)) z := by sorry
