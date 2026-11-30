-- Prove2me | Theorems.hex_34.hex_bb.Thm_GlobalTheory_CompanionTheory_ReesUp_inj_iff
-- name    : GlobalTheory.CompanionTheory.ReesUp.inj_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:12:07.995162+00:00
-- url     : https://prove2.me/theorems/34bbdba3-d693-51fa-ade6-94cd7341ab97
-- title:
--   Rees Up: inj iff
-- statement:
--   The Rees Up construction uses the inj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L80-L94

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

theorem GlobalTheory.CompanionTheory.ReesUp.inj_iff (F : C ⥤ ModuleCat.{w} R) (G : C' ⥤ C) (j : ℕ) :
    InjUpTo (1 : R) ((Mor.restrict F G).pull j) ↔
      ∀ a, d F j a = 0 → (Mor.restrict F G).pullC j a ∈ (cx (G ⋙ F)).B j → a ∈ (cx F).B j := by sorry
