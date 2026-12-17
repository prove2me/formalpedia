-- Prove2me | Theorems.hex_2d.hex_67.Thm_GlobalTheory_OrdPush_finsum_ord_mul_inertiaDeg
-- name    : GlobalTheory.OrdPush.finsum_ord_mul_inertiaDeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:56:00.165382+00:00
-- url     : https://prove2.me/theorems/2d678108-0d50-555c-9a9d-c958c2c49001
-- title:
--   Ord Push: finsum ord mul inertia Deg
-- statement:
--   The Ord Push construction uses the finsum ord mul inertia Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrdPullbackMulResidueDegreeCodimOne.lean#L60-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrdPullbackMulResidueDegreeCodimOne.lean#L60-L135

import Mathlib
import Definitions.hex_59.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdMulInertiaDegEqFinrankMulOrd
import Definitions.hex_7a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeEqInertiaDegAffineChart
import Definitions.hex_1a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaDegBotEqFinrankFiniteDomain
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_1d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdPullbackMulResidueDegreeCodimOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
open GlobalTheory GlobalTheory.OrdPush

theorem GlobalTheory.OrdPush.finsum_ord_mul_inertiaDeg (R S A : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] (hinj : Function.Injective (algebraMap R S))
    (p : PrimeSpectrum R) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra R A] [IsLocalization.AtPrime A p.asIdeal] (hdim : ringKrullDim A = 1)
    (a : R) (ha : a ≠ 0) :
    ∑ᶠ Q ∈ {Q : PrimeSpectrum S | PrimeSpectrum.comap (algebraMap R S) Q = p},
      ((Ring.ord (Localization.AtPrime Q.asIdeal)
        (algebraMap S _ (algebraMap R S a))).toNat : ℤ) * (Q.asIdeal.inertiaDeg R : ℤ) =
      (Module.finrank R S : ℤ) * ((Ring.ord A (algebraMap R A a)).toNat : ℤ) := by sorry
