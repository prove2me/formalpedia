-- Prove2me | Theorems.hex_1b.hex_5b.Thm_GlobalTheory_CompanionTheory_RankinSelberg_ne_zero_of_ord
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.ne_zero_of_ord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:39.217059+00:00
-- url     : https://prove2.me/theorems/1b5b93e1-aab3-571d-8c7a-17475e11bd84
-- title:
--   Rankin Selberg: ne zero of ord
-- statement:
--   The Rankin Selberg construction uses the ne zero of ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerNewform.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedWhittakerNewform.lean#L85-L87

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_cd.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerNewform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinSelberg.ne_zero_of_ord {y : F} (hy : ord y = -1) : y ≠ 0 := by sorry
