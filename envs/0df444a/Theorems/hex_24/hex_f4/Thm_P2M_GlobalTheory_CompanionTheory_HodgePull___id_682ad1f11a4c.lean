-- Prove2me | Theorems.hex_24.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_HodgePull___id_682ad1f11a4c
-- name    : P2M_GlobalTheory_CompanionTheory_HodgePull___id_682ad1f11a4c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:56.860762+00:00
-- url     : https://prove2.me/theorems/24f41f57-d111-50a2-a755-ad5245e4d4e1
-- title:
--   P2 M Global Theory Companion Theory Hodge Pull   id 682ad1f11a4c: P2 M Global Theory Companion Theory Hodge Pull   id 682ad1f11a4c
-- statement:
--   The P2 M Global Theory Companion Theory Hodge Pull   id 682ad1f11a4c construction uses the P2 M Global Theory Companion Theory Hodge Pull   id 682ad1f11a4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorId.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorId.lean#L51-L55

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorId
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.Pb GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgePull
variable {K : Type} [CommRing K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

theorem P2M_GlobalTheory_CompanionTheory_HodgePull___id_682ad1f11a4c (a : ℕ) (T : Thick (smFun X q)) (y : (grT (smFun X q) a).obj T) :
    (idMor q a).τ T y = y := by sorry

alias «GlobalTheory».«CompanionTheory».«HodgePull».«τ_id» := P2M_GlobalTheory_CompanionTheory_HodgePull___id_682ad1f11a4c
