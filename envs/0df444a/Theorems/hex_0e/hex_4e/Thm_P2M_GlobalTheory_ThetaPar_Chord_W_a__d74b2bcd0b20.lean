-- Prove2me | Theorems.hex_0e.hex_4e.Thm_P2M_GlobalTheory_ThetaPar_Chord_W_a__d74b2bcd0b20
-- name    : P2M_GlobalTheory_ThetaPar_Chord_W_a__d74b2bcd0b20
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:36.855373+00:00
-- url     : https://prove2.me/theorems/0e4e96eb-cfa3-5897-929e-57c0a0a22474
-- title:
--   P2 M Global Theory Theta Par Chord W a  d74b2bcd0b20: P2 M Global Theory Theta Par Chord W a  d74b2bcd0b20
-- statement:
--   The P2 M Global Theory Theta Par Chord W a  d74b2bcd0b20 construction uses the P2 M Global Theory Theta Par Chord W a  d74b2bcd0b20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicModelChordLawSumAndDifference.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicModelChordLawSumAndDifference.lean#L45-L47

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassCurvePointOfLatticeAddOfGeneric
import Definitions.hex_79.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar GlobalTheory.ThetaPar.Chord
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_ThetaPar_Chord_W_a__d74b2bcd0b20 (g : GL3Theta.G1 p) :
    g.W.a₃ = ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ 3 * (2 * g.C.t) := by sorry

alias «GlobalTheory».«ThetaPar».«Chord».«W_a₃» := P2M_GlobalTheory_ThetaPar_Chord_W_a__d74b2bcd0b20
