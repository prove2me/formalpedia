-- Prove2me | Theorems.hex_32.hex_de.Thm_GlobalTheory_LatAway_mapRingHom_comp_algebraMap
-- name    : GlobalTheory.LatAway.mapRingHom_comp_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:39:36.609276+00:00
-- url     : https://prove2.me/theorems/32de33ba-9540-599b-8151-c10a55f2a581
-- title:
--   Lat Away: map Ring Hom comp algebra Map
-- statement:
--   The Lat Away construction uses the map Ring Hom comp algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace.lean#L14-L21

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_70.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatioStatement
import Definitions.hex_e8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixOneAtPlaceScaledPreservesCompletedLaStatement
import Definitions.hex_33.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LatAway

theorem GlobalTheory.LatAway.mapRingHom_comp_algebraMap {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) :
    (RingOfIntegers.mapRingHom (σ : E →+* E)).comp (algebraMap (𝓞 F) (𝓞 E)) = algebraMap (𝓞 F) (𝓞 E) := by sorry
