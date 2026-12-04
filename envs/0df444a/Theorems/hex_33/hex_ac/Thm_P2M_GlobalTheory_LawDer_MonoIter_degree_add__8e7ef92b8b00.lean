-- Prove2me | Theorems.hex_33.hex_ac.Thm_P2M_GlobalTheory_LawDer_MonoIter_degree_add__8e7ef92b8b00
-- name    : P2M_GlobalTheory_LawDer_MonoIter_degree_add__8e7ef92b8b00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:06.689898+00:00
-- url     : https://prove2.me/theorems/33ac895f-3aac-5cdd-a174-b0b653b97c02
-- title:
--   P2 M Global Theory Law Der Mono Iter degree add  8e7ef92b8b00: P2 M Global Theory Law Der Mono Iter degree add  8e7ef92b8b00
-- statement:
--   The P2 M Global Theory Law Der Mono Iter degree add  8e7ef92b8b00 construction uses the P2 M Global Theory Law Der Mono Iter degree add  8e7ef92b8b00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIterateInvariantDerivationMonomial.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffIterateInvariantDerivationMonomial.lean#L17-L18

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}

theorem P2M_GlobalTheory_LawDer_MonoIter_degree_add__8e7ef92b8b00 (a b : Fin d →₀ ℕ) : (a + b).degree = a.degree + b.degree := by sorry

alias «GlobalTheory».«LawDer».«MonoIter».«degree_add'» := P2M_GlobalTheory_LawDer_MonoIter_degree_add__8e7ef92b8b00
