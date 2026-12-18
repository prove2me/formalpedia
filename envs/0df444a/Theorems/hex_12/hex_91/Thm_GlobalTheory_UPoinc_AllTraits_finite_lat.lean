-- Prove2me | Theorems.hex_12.hex_91.Thm_GlobalTheory_UPoinc_AllTraits_finite_lat
-- name    : GlobalTheory.UPoinc.AllTraits.finite_lat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:11:12.672655+00:00
-- url     : https://prove2.me/theorems/1291d3de-ba57-52f6-9d9e-38ae22826fa9
-- title:
--   All Traits: finite lat
-- statement:
--   The All Traits construction uses the finite lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorOrdersAllTraitsOverModuli.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorOrdersAllTraitsOverModuli.lean#L76-L77

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_f9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrWithProportionalValuations
import Definitions.hex_14.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTraitStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_83.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdealAlongStalkPointEqMap
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_45.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomAdicCompletionExtend
import Definitions.hex_f9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongEqTopOfNotMemSupport
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLocalPeriodsThetaModelStatement
import Definitions.hex_2b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughOpenOfStalkCompleteDvrStatement
import Definitions.hex_ec.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorOrdersAllTraitsOverModuli
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.AllTraits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.UPoinc.AllTraits.finite_lat (T : UTrait Xo c) : Module.Finite (𝓞 E) T.P.D.toPre.X := by sorry
