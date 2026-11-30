-- Prove2me | Theorems.hex_15.hex_1f.Thm_GlobalTheory_EtC_coindRes_exists
-- name    : GlobalTheory.EtC.coindRes_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:20.496626+00:00
-- url     : https://prove2.me/theorems/151f07f2-3cf1-5624-96c6-49de7884dd3d
-- title:
--   Et C: coind Res exists
-- statement:
--   The Et C construction uses the coind Res exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoinducedSheafInjectiveResolutionFreeExact.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoinducedSheafInjectiveResolutionFreeExact.lean#L12-L48

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_e3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModuleStatement
import Definitions.hex_56.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftEtaleSheafOfLinearMapsExactStatement
import Definitions.hex_91.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIsoStatement
import Definitions.hex_ab.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem GlobalTheory.EtC.coindRes_exists : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (J : Shv R) [Injective J], (∀ P : PSh, Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J)) → ∃ (C : Cx R) (ε : sgl ((restr φ).obj ((coind φ).obj J)) ⟶ C), C.IsStrictlyGE 0 ∧ (∀ t, Injective (C.X t)) ∧ QuasiIso ε ∧ ∀ (P : PSh) (n : ℤ), 0 < n → Subsingleton (CohomologyClass (sgl ((free R).obj P)) C n) := by sorry
