-- Prove2me | Theorems.hex_2c.hex_3a.Thm_GlobalTheory_InteriorKS_constPt_spMap
-- name    : GlobalTheory.InteriorKS.constPt_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:15:14.893925+00:00
-- url     : https://prove2.me/theorems/2c3a5d20-48ef-5a3d-8ae9-83eb1808a4af
-- title:
--   Interior KS: const Pt sp Map
-- statement:
--   The Interior KS construction uses the const Pt sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerInjectiveClosedInteriorPoint.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerInjectiveClosedInteriorPoint.lean#L93-L96

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerZeroTangentTrivial
import Definitions.hex_c3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiLinear
import Definitions.hex_d3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentPhiAdditive
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionDualNumberPointEqConstantCharZero
import Definitions.hex_93.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoTangentPullConstantDeformation
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EndoConstantFamilyDualNumbersEqBaseChange
import Definitions.hex_9b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsConstKOfLocDerK
import Definitions.hex_ab.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalLocDerOfIsCob
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSpDualNumber
import Definitions.hex_de.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfValR
import Definitions.hex_97.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerInjectiveClosedInteriorPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.InteriorKS

theorem GlobalTheory.InteriorKS.constPt_spMap {K R : Type} [Field K] [CommRing R] (ψ : R →+* DualNumber K) :
    constPt (spMap ψ) = spMap (dualConst ψ) := by sorry
