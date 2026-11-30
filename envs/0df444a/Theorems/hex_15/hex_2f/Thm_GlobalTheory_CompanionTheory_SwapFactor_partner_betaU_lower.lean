-- Prove2me | Theorems.hex_15.hex_2f.Thm_GlobalTheory_CompanionTheory_SwapFactor_partner_betaU_lower
-- name    : GlobalTheory.CompanionTheory.SwapFactor.partner_betaU_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:25:05.307+00:00
-- url     : https://prove2.me/theorems/152fe5dc-3833-52fb-a9d6-a6983201a603
-- title:
--   Swap Factor: partner beta U lower
-- statement:
--   The Swap Factor construction uses the partner beta U lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionRootBorelDecomp.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionRootBorelDecomp.lean#L29-L34

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_8d.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionRootBorelDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapFactor
variable {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.SwapFactor.partner_betaU_lower (σ : L →+* L) (x : L) (hx : x ≠ 0) : partner σ (betaU x hx) 1 0 = 0 := by sorry
