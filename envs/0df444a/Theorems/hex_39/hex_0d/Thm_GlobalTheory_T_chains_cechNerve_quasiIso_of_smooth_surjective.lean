-- Prove2me | Theorems.hex_39.hex_0d.Thm_GlobalTheory_T_chains_cechNerve_quasiIso_of_smooth_surjective
-- name    : GlobalTheory.T.chains_cechNerve_quasiIso_of_smooth_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:37.519947+00:00
-- url     : https://prove2.me/theorems/390d9335-4178-5cdf-a63f-7b0916576a6a
-- title:
--   T: chains cech Nerve quasi Iso of smooth surjective
-- statement:
--   The T construction uses the chains cech Nerve quasi Iso of smooth surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSmoothSurjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainsCechNerveQuasiIsoOfSmoothSurjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_14.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsCechNerveQuasiIsoOfSmoothSurjectiveStatement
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

theorem GlobalTheory.T.chains_cechNerve_quasiIso_of_smooth_surjective : ∀ (R : Type) [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) [Smooth f] [Surjective f], QuasiIso ((chains R).map (cechAug f)) := by sorry
