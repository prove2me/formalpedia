-- Prove2me | Theorems.hex_1c.hex_31.Thm_GlobalTheory_CompanionTheory_EtNatProof_etNat
-- name    : GlobalTheory.CompanionTheory.EtNatProof.etNat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:21.869698+00:00
-- url     : https://prove2.me/theorems/1c31f5be-ede9-58ae-8cb0-cae8ba1dff58
-- title:
--   Et Nat Proof: et Nat
-- statement:
--   The Et Nat Proof construction uses the et Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapZero.lean#L48-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapZero.lean#L48-L69

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_f9.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KapZero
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtNatProof

theorem GlobalTheory.CompanionTheory.EtNatProof.etNat : CrystallineSemistableComparison.E.EtSpec → CrystallineSemistableComparison.E.EdgeMap → CrystallineSemistableComparison.E.RepBasic → CrystallineSemistableComparison.E.KapSpec → CrystallineSemistableComparison.E.TwZero → CrystallineSemistableComparison.E.EtNat := by sorry
