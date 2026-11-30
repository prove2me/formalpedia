-- Prove2me | Theorems.hex_37.hex_e7.Thm_GlobalTheory_CompanionTheory_ReesUp_d_shift
-- name    : GlobalTheory.CompanionTheory.ReesUp.d_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:29.569765+00:00
-- url     : https://prove2.me/theorems/37e7f4f2-3216-5bc0-bba8-afb73b99f143
-- title:
--   Rees Up: d shift
-- statement:
--   The Rees Up construction uses the d shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L172-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L172-L188

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)

theorem GlobalTheory.CompanionTheory.ReesUp.d_shift {μ' ξ : R} (hμ : Φ.μ = μ' * ξ)
    (hξ : ∀ r T x, x ∈ (Φ.S r).S T → ξ • x ∈ (Φ.S (r + 1)).S T) {n : ℕ} (y : Cn Φ.rees (n + 1))
    (x : ∀ r, Cn (Φ.S r).fn n) (hx : ∀ r, d (Φ.S r).fn n (x r) = μ' • comp Φ r y) :
    d Φ.rees n (shiftC Φ fun r => (Mor.ofNatTrans (up Φ ξ hξ r)).pullC n (x r)) = (X : ℤ[X]) • y := by sorry
