-- Prove2me | Theorems.hex_1b.hex_d7.Thm_GlobalTheory_OrdPull_ord_isLocalization
-- name    : GlobalTheory.OrdPull.ord_isLocalization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:31:35.636055+00:00
-- url     : https://prove2.me/theorems/1bd7206a-fc7b-5e70-9277-4bc04c02289e
-- title:
--   Ord Pull: ord is Localization
-- statement:
--   The Ord Pull construction uses the ord is Localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSchemeOrdPullbackResidueDegreeCodimOne.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSchemeOrdPullbackResidueDegreeCodimOne.lean#L28-L32

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_d7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericallyFiniteFiniteNearCodimOnePointStatement
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdMulInertiaDegEqFinrankMulOrdStatement
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeEqInertiaDegAffineChartStatement
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaDegBotEqFinrankFiniteDomainStatement
import Definitions.hex_51.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSchemeOrdPullbackResidueDegreeCodimOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.OrdPull

theorem GlobalTheory.OrdPull.ord_isLocalization {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization.AtPrime A p] (a : R) :
    Ring.ord A (algebraMap R A a) = Ring.ord (Localization.AtPrime p) (algebraMap R _ a) := by sorry
