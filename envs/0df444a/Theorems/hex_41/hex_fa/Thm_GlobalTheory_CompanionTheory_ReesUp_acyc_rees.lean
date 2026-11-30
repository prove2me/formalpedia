-- Prove2me | Theorems.hex_41.hex_fa.Thm_GlobalTheory_CompanionTheory_ReesUp_acyc_rees
-- name    : GlobalTheory.CompanionTheory.ReesUp.acyc_rees
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:28.197035+00:00
-- url     : https://prove2.me/theorems/41fa8caa-08da-573c-8e47-0311afbd814f
-- title:
--   Rees Up: acyc rees
-- statement:
--   The Rees Up construction uses the acyc rees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L237-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompShiftZero.lean#L237-L269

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

theorem GlobalTheory.CompanionTheory.ReesUp.acyc_rees {T T' : C} (i : T ⟶ T') (g : T' ⟶ T') (h : Φ.FAcyc i g) :
    Acyc1 (X : ℤ[X]) (Φ.rees.map i).hom (Φ.rees.map g).hom := by sorry
