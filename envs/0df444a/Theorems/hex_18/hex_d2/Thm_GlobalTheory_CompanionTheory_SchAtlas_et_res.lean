-- Prove2me | Theorems.hex_18.hex_d2.Thm_GlobalTheory_CompanionTheory_SchAtlas_et_res
-- name    : GlobalTheory.CompanionTheory.SchAtlas.et_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:36.565029+00:00
-- url     : https://prove2.me/theorems/18d25d11-4d26-509d-afb6-4b5cf2c83933
-- title:
--   Sch Atlas: et res
-- statement:
--   The Sch Atlas construction uses the et res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PreimageOpenTopOfJacobsonSurjection.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PreimageOpenTopOfJacobsonSurjection.lean#L66-L76

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_d4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PreimageOpenTopOfJacobsonSurjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchAtlas
open GlobalTheory.AbLaw GlobalTheory.PrimSec
variable {O : Type} [CommRing O] {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.SchAtlas.et_res (q : X ⟶ Spec (CommRingCat.of O)) {U W : X.Opens} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) {d : ℕ} (t : Fin d → Γ(X, U))
    (et : (MvPolynomial.eval₂Hom (cst q U) t).Etale) :
    (MvPolynomial.eval₂Hom (cst q W) fun k => rs X h (t k)).Etale := by sorry
