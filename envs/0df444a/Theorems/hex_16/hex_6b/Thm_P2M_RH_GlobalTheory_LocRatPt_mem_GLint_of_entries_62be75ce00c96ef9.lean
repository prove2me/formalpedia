-- Prove2me | Theorems.hex_16.hex_6b.Thm_P2M_RH_GlobalTheory_LocRatPt_mem_GLint_of_entries_62be75ce00c96ef9
-- name    : P2M_RH_GlobalTheory_LocRatPt_mem_GLint_of_entries_62be75ce00c96ef9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:23.692818+00:00
-- url     : https://prove2.me/theorems/166bac7f-d764-53b7-8519-25f59d1bf0a7
-- title:
--   P2 M RH Global Theory Loc Rat Pt mem GLint of entries 62be75ce00c96ef9: P2 M RH Global Theory Loc Rat Pt mem GLint of entries 62be75ce00c96ef9
-- statement:
--   The P2 M RH Global Theory Loc Rat Pt mem GLint of entries 62be75ce00c96ef9 construction uses the P2 M RH Global Theory Loc Rat Pt mem GLint of entries 62be75ce00c96ef9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/LocalPointsIntegralAlmostAll.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/LocalPointsIntegralAlmostAll.lean#L53-L63

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_01.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CocycleMultiplicative
import Definitions.hex_9e.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalPointsIntegralAlmostAll
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocRatPt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_RH_GlobalTheory_LocRatPt_mem_GLint_of_entries_62be75ce00c96ef9 {K : Type} [Field K] {O : Subring K} {x : GL (Fin n) K} (h1 : ∀ i j, x.1 i j ∈ O)
    (h2 : ∀ i j, (x⁻¹).1 i j ∈ O) : x ∈ GLint (Fin n) O := by sorry

alias «GlobalTheory».«LocRatPt».«mem_GLint_of_entries» := P2M_RH_GlobalTheory_LocRatPt_mem_GLint_of_entries_62be75ce00c96ef9
