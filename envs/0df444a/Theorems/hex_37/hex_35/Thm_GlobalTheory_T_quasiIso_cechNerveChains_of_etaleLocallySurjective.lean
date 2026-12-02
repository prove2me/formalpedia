-- Prove2me | Theorems.hex_37.hex_35.Thm_GlobalTheory_T_quasiIso_cechNerveChains_of_etaleLocallySurjective
-- name    : GlobalTheory.T.quasiIso_cechNerveChains_of_etaleLocallySurjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:39:49.474168+00:00
-- url     : https://prove2.me/theorems/3735654a-c8bb-5fd9-b439-379b6777b4ac
-- title:
--   T: quasi Iso cech Nerve Chains of etale Locally Surjective
-- statement:
--   The T construction uses the quasi Iso cech Nerve Chains of etale Locally Surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoCechNerveChainsOfEtaleLocallySurjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiIsoCechNerveChainsOfEtaleLocallySurjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoCechNerveChainsOfEtaleLocallySurjective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoCechNerveChainsOfEtaleLocallySurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quasiIso_cechNerveChains_of_etaleLocallySurjective : ∀ (R : Type) [CommRing R] {P Q : PSh} (φ : P ⟶ Q), (∀ U (y : Q.obj (op U)), Loc U fun V g => ∃ x, φ.app (op V) x = Q.map g.op y) → QuasiIso ((chains R).map (show (Arrow.mk φ).cechNerve ⟶ disc.obj Q from (Arrow.mk φ).augmentedCechNerve.hom)) := by sorry
