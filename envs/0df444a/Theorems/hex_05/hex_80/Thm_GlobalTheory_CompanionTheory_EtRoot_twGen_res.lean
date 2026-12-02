-- Prove2me | Theorems.hex_05.hex_80.Thm_GlobalTheory_CompanionTheory_EtRoot_twGen_res
-- name    : GlobalTheory.CompanionTheory.EtRoot.twGen_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:27:38.016539+00:00
-- url     : https://prove2.me/theorems/05804d9d-f920-58bd-a074-01c99bca8507
-- title:
--   Et Root: tw Gen res
-- statement:
--   The Et Root construction uses the tw Gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResGenRes.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResGenRes.lean#L10-L21

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_13.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResGenRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtRoot
open CochainComplex CochainComplex.HomComplex

theorem GlobalTheory.CompanionTheory.EtRoot.twGen_res {q : ℕ} (i : ℤ) {V U : Scheme.{0}} (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen i ζ) = twGen i (primRes g ζ) := by sorry
