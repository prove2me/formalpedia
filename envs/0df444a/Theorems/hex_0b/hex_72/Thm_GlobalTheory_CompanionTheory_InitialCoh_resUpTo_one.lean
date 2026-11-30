-- Prove2me | Theorems.hex_0b.hex_72.Thm_GlobalTheory_CompanionTheory_InitialCoh_resUpTo_one
-- name    : GlobalTheory.CompanionTheory.InitialCoh.resUpTo_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:18.211787+00:00
-- url     : https://prove2.me/theorems/0b72e0dd-c3de-5748-bac6-d27e8f233323
-- title:
--   Initial Coh: res Up To one
-- statement:
--   The Initial Coh construction uses the res Up To one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InitialObjectAugmentedResolution.lean#L106-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InitialObjectAugmentedResolution.lean#L106-L134

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_6f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InitialCoh
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T₀ : C}

theorem GlobalTheory.CompanionTheory.InitialCoh.resUpTo_one (F : C ⥤ ModuleCat.{w} R) (T₀ : C) (h : Limits.IsInitial T₀) :
    (cx F).ResUpTo 1 (aug F fun T => (F.map (h.to T)).hom) := by sorry
