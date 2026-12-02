-- Prove2me | Theorems.hex_31.hex_66.Thm_GlobalTheory_CompanionTheory_FKum_sharp_nat
-- name    : GlobalTheory.CompanionTheory.FKum.sharp_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:42.788633+00:00
-- url     : https://prove2.me/theorems/31666be3-a4b9-5a2b-8240-38c557f1ddb1
-- title:
--   FKum: sharp nat
-- statement:
--   The FKum construction uses the sharp nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L20-L24

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FKum.sharp_nat {A B : PAlg l} (f : A ⟶ B) (a : A.A) :
    PAlg.mapU f (A.sharp a) = B.sharp (PAlg.Hom.f f a) := by sorry
