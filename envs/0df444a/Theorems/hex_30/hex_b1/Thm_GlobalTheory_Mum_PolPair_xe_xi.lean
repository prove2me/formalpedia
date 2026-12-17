-- Prove2me | Theorems.hex_30.hex_b1.Thm_GlobalTheory_Mum_PolPair_xe_xi
-- name    : GlobalTheory.Mum.PolPair.xe_xi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:51:54.374253+00:00
-- url     : https://prove2.me/theorems/30b1150d-12f6-5ec8-94a6-c6384e7243a7
-- title:
--   Pol Pair: xe xi
-- statement:
--   The Pol Pair construction uses the xe xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordIsoPeriodsFactorTensorPolarised.lean#L338-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordIsoPeriodsFactorTensorPolarised.lean#L338-L340

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_59.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamPtsPull
import Definitions.hex_c8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinCombPullbackTransportIsoWithValues
import Definitions.hex_61.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoCompLinCombGenerator
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeStepGeneratorTensorPowerPairs
import Definitions.hex_e1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaValueProductFormulaDegeneration
import Definitions.hex_97.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoGluedFromLinCombPullback
import Definitions.hex_52.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordIsoPeriodsFactorTensorPolarised
import Theorems.hex_f7.hex_1b.Thm_GlobalTheory_Mum_PowLim_xe_xi
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_Mum_Tens_xe_xi
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_TensPair_xe_xi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PolPair

theorem GlobalTheory.Mum.PolPair.xe_xi {R : Type} [CommRing R] [IsDomain R] {Q : Data R} {D' : DegPre R} {r : ℕ}
    (xe : D'.X ≃+ (Fin r → Q.X)) (i₀ i : Fin r) (a : Q.X) : xe (PowLim.xi xe i₀ a) i = if i = i₀ then a else 0 := by sorry
