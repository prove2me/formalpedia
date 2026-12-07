-- Prove2me | Theorems.hex_41.hex_72.Thm_GlobalTheory_CompanionTheory_GL2LocalData_WRepProof_rightRule_all
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.WRepProof.rightRule_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:25.555253+00:00
-- url     : https://prove2.me/theorems/41724799-b9da-5ed5-bb67-ce997d207c46
-- title:
--   WRep Proof: right Rule all
-- statement:
--   The WRep Proof construction uses the right Rule all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationHypothesis.lean#L27-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationHypothesis.lean#L27-L58

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
import Definitions.hex_04.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompUnitMul
import Definitions.hex_f3.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesisStatement
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesis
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.WRepProof

theorem GlobalTheory.CompanionTheory.GL2LocalData.WRepProof.rightRule_all {F X : Type} [Field F] {R : Matrix (Fin 2) (Fin 2) F → X → X} {S : Set X}
    (hS : ∀ g : Matrix (Fin 2) (Fin 2) F, g.det = 1 → ∀ Φ ∈ S, R g Φ ∈ S)
    (hN : ∀ b : F, RightRule R S !![1, b; 0, 1])
    (hM : ∀ s : Fˣ, RightRule R S !![(s : F), 0; 0, ((s⁻¹ : Fˣ) : F)])
    (hW : RightRule R S !![0, 1; -1, 0])
    (h : Matrix (Fin 2) (Fin 2) F) (hh : h.det = 1) : RightRule R S h := by sorry
