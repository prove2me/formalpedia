-- Prove2me | solution 1 for GlobalTheory.CoefDuty.duties_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:24.368629+00:00
-- url     : https://prove2.me/submissions/d932ea7c-6527-46b4-842b-a7456bb6f417

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneOfCoefRingTakenAtLiveLocalisationsStatement
import Definitions.hex_d3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneTypePrimeOfCoefRingTakenAtLiveStatement
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLarge
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_T_designConditionAll_of_cheb_of_takenAll
import Theorems.hex_93.hex_72.Thm_GlobalTheory_T_rowFiveOneTypePrime_of_coefRingTakenAtLive
import Theorems.hex_c2.hex_9f.Thm_GlobalTheory_abs_irreducible_distinct_constituents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.CoefDuty
namespace GlobalTheory.CoefDuty
theorem _root_.solution : GlobalTheory.TwSys.Cheb → ∀ D : D7, Large D → SumRepresentations.Conclusion41 D → AutomorphicSideWildInertia.ResidualIrreducibleGood D → Duties D := by
  intro hC D hL h41 hRho
  obtain ⟨hO, hS, hT⟩ := hL
  exact ⟨hO, fun i r hr => GlobalTheory.abs_irreducible_distinct_constituents D h41 hS i r hr,
    GlobalTheory.T.designConditionAll_of_cheb_of_takenAll hC D hT, GlobalTheory.T.rowFiveOneTypePrime_of_coefRingTakenAtLive hC D hRho hT⟩
end GlobalTheory.CoefDuty
