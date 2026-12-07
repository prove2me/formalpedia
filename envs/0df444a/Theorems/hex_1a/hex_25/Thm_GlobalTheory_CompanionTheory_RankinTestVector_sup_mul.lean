-- Prove2me | Theorems.hex_1a.hex_25.Thm_GlobalTheory_CompanionTheory_RankinTestVector_sup_mul
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.sup_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:54.098324+00:00
-- url     : https://prove2.me/theorems/1a25d983-6028-5210-8a71-d812f3c80149
-- title:
--   Rankin Test Vector: sup mul
-- statement:
--   The Rankin Test Vector construction uses the sup mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L159-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L159-L179

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.sup_mul {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) F} (hx : x ∈ GLnLocal.integralGL F 2)
    (hc : x 1 0 ∈ valBall F (n : ℤ)) {r : Fin 2 → F} (hr : Sup n r) :
    Sup n (r ᵥ* (x : Matrix (Fin 2) (Fin 2) F)) := by sorry
