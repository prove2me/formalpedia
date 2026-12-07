-- Prove2me | Theorems.hex_20.hex_0a.Thm_GlobalTheory_CompanionTheory_GL2LocalData_HaarTinv_tinv_hG
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv.tinv_hG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:10.327322+00:00
-- url     : https://prove2.me/theorems/200aebce-a375-5318-adfe-065753856f62
-- title:
--   Haar Tinv: tinv h G
-- statement:
--   The Haar Tinv construction uses the tinv h G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableTinvIff.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableTinvIff.lean#L72-L74

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTinvIff
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv.tinv_hG : ForS fun F _ _ _ _ _ _ ψ =>
    Measure.map (tinv : GL (Fin 2) F → GL (Fin 2) F) (LFS.hG ψ) = LFS.hG ψ := by sorry
