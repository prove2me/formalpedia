-- Prove2me | Theorems.hex_3d.hex_fa.Thm_GlobalTheory_CompanionTheory_ConverseGL3_term_Y
-- name    : GlobalTheory.CompanionTheory.ConverseGL3.term_Y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:40.488387+00:00
-- url     : https://prove2.me/theorems/3dfa43b9-c728-592d-9c60-653f358a96ea
-- title:
--   Converse GL3: term Y
-- statement:
--   The Converse GL3 construction uses the term Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L114-L128

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_bc.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3
local notation "A" => algebraMap ℚ 𝔸[ℚ]
attribute [local instance] GlobalTheory.CompanionTheory.ConverseGL3.countable_GL2

theorem GlobalTheory.CompanionTheory.ConverseGL3.term_Y {W : G3 → ℂ} (hpsi : ∀ x y z g, W (uni x y z * g) = (adelicChar ℚ (x + z) : ℂ) * W g)
    (γ : GL (Fin 2) ℚ) (g : G3) :
    ∫ y in vecDomain ℚ (Fin 2), W (dia (e1 γ) * (uni 0 (y 0) (y 1) * g)) ∂vecMeasure ℚ (Fin 2) = 0 := by sorry
