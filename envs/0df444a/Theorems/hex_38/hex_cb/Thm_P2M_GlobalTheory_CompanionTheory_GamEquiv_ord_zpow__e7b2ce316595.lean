-- Prove2me | Theorems.hex_38.hex_cb.Thm_P2M_GlobalTheory_CompanionTheory_GamEquiv_ord_zpow__e7b2ce316595
-- name    : P2M_GlobalTheory_CompanionTheory_GamEquiv_ord_zpow__e7b2ce316595
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:50.611776+00:00
-- url     : https://prove2.me/theorems/38cb8847-9941-568f-a209-b9420328541d
-- title:
--   P2 M Global Theory Companion Theory Gam Equiv ord zpow  e7b2ce316595: P2 M Global Theory Companion Theory Gam Equiv ord zpow  e7b2ce316595
-- statement:
--   The P2 M Global Theory Companion Theory Gam Equiv ord zpow  e7b2ce316595 construction uses the P2 M Global Theory Companion Theory Gam Equiv ord zpow  e7b2ce316595 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GammaFactorTransportRingEquiv.lean#L18-L20

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']

theorem P2M_GlobalTheory_CompanionTheory_GamEquiv_ord_zpow__e7b2ce316595 {x : F} (hx : x ≠ 0) (k : ℤ) : ord (x ^ k) = k * ord x := by sorry

alias «GlobalTheory».«CompanionTheory».«GamEquiv».«ord_zpow'» := P2M_GlobalTheory_CompanionTheory_GamEquiv_ord_zpow__e7b2ce316595
