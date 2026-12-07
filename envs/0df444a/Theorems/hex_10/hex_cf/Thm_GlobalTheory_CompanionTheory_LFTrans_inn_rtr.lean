-- Prove2me | Theorems.hex_10.hex_cf.Thm_GlobalTheory_CompanionTheory_LFTrans_inn_rtr
-- name    : GlobalTheory.CompanionTheory.LFTrans.inn_rtr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:36.486876+00:00
-- url     : https://prove2.me/theorems/10cf3a90-d003-51d0-9a5e-8dc0561662cb
-- title:
--   LFTrans: inn rtr
-- statement:
--   The LFTrans construction uses the inn rtr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionTranslation.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionTranslation.lean#L40-L46

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTrans
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFTrans.inn_rtr (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ)
    (h : GL (Fin 3) F) (k : GL (Fin 2) F) (g : GL (Fin 3) F) :
    inn ψ (rtr h Φ) k g = mp (GeneralLinearGroup.det h) 1 * inn ψ Φ k (g * h) := by sorry
