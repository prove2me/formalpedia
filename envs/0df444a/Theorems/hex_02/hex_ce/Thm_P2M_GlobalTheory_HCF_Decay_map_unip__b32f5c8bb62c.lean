-- Prove2me | Theorems.hex_02.hex_ce.Thm_P2M_GlobalTheory_HCF_Decay_map_unip__b32f5c8bb62c
-- name    : P2M_GlobalTheory_HCF_Decay_map_unip__b32f5c8bb62c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:42.308359+00:00
-- url     : https://prove2.me/theorems/02ce0ee5-85a8-568c-bd03-464428ab7cb3
-- title:
--   P2 M Global Theory HCF Decay map unip  b32f5c8bb62c: P2 M Global Theory HCF Decay map unip  b32f5c8bb62c
-- statement:
--   The P2 M Global Theory HCF Decay map unip  b32f5c8bb62c construction uses the P2 M Global Theory HCF Decay map unip  b32f5c8bb62c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalRapidDecayOneSimpleRoot.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalRapidDecayOneSimpleRoot.lean#L92-L97

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfAlternatingSumScaledUnipFDStatement
import Definitions.hex_43.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpanStatement
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSqStatement
import Definitions.hex_e7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLeStatement
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRapidDecayOneSimpleRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Decay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_HCF_Decay_map_unip__b32f5c8bb62c {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {r : ℕ} (P : BlockIx a r → R) :
    Matrix.GeneralLinearGroup.map f (unip P) = unip (fun p => f (P p)) := by sorry

alias «GlobalTheory».«HCF».«Decay».«map_unip'» := P2M_GlobalTheory_HCF_Decay_map_unip__b32f5c8bb62c
