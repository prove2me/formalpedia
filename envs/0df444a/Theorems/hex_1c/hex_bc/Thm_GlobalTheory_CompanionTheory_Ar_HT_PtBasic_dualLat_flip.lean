-- Prove2me | Theorems.hex_1c.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_HT_PtBasic_dualLat_flip
-- name    : GlobalTheory.CompanionTheory.Ar.HT.PtBasic.dualLat_flip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:50:31.802338+00:00
-- url     : https://prove2.me/theorems/1cbcb2c2-d41f-5003-8119-7a5294a881ff
-- title:
--   Pt Basic: dual Lat flip
-- statement:
--   The Pt Basic construction uses the dual Lat flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwoMulFinrank.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwoMulFinrank.lean#L81-L86

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)

theorem GlobalTheory.CompanionTheory.Ar.HT.PtBasic.dualLat_flip : dualLat P.e.flip P.T = P.T := by sorry
