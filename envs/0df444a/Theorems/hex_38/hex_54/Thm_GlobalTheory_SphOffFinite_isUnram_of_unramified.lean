-- Prove2me | Theorems.hex_38.hex_54.Thm_GlobalTheory_SphOffFinite_isUnram_of_unramified
-- name    : GlobalTheory.SphOffFinite.isUnram_of_unramified
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:05:50.988791+00:00
-- url     : https://prove2.me/theorems/3854bbe7-5ee0-5de2-8249-2a3ce037f41f
-- title:
--   Sph Off Finite: is Unram of unramified
-- statement:
--   The Sph Off Finite construction uses the is Unram of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedPlacesSpherical.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedPlacesSpherical.lean#L68-L72

import Mathlib
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchFiniteSetVacuum
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_ee.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabilizerFixesVacuumStatement
import Definitions.hex_d5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalAtFinitePlaceUnitaryGroupStatement
import Definitions.hex_bb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlaceStatement
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnramifiedAwayDifferent
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceSchwartzBruhatVacuumConditionEqSmul
import Definitions.hex_92.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceTensorLatticeSelfDualStatement
import Definitions.hex_69.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumSplitPlaceIndicatorStatement
import Definitions.hex_b5.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedPlacesSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SphOffFinite

theorem GlobalTheory.SphOffFinite.isUnram_of_unramified {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (h : Algebra.Unramified (𝓞 F) (𝓞 E)) (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) : Formalism.MainNotions.SchurIrreducible.IsUnram (E := E) v := by sorry
