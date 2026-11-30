-- Prove2me | Theorems.hex_31.hex_0f.Thm_GlobalTheory_MomOne_cmLatticeHermitianForm_add_left
-- name    : GlobalTheory.MomOne.cmLatticeHermitianForm_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:37:50.393925+00:00
-- url     : https://prove2.me/theorems/310ff31f-ee83-403e-b842-eada47c5cf67
-- title:
--   Mom One: cm Lattice Hermitian Form add left
-- statement:
--   The Mom One construction uses the cm Lattice Hermitian Form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmLatticeHeisenbergRelationsOneVariable.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmLatticeHeisenbergRelationsOneVariable.lean#L9-L10

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_67.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne

theorem GlobalTheory.MomOne.cmLatticeHermitianForm_add_left (d : ℕ) (x y z : ℂ) : h1 d (x + y) z = h1 d x z + h1 d y z := by sorry
