-- Prove2me | Theorems.hex_0c.hex_9d.Thm_GlobalTheory_FlatPairing_exists_primitive
-- name    : GlobalTheory.FlatPairing.exists_primitive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:22:20.978418+00:00
-- url     : https://prove2.me/theorems/0c9d04e2-ed25-5796-b843-c961c9352bf1
-- title:
--   Flat Pairing: exists primitive
-- statement:
--   The Flat Pairing construction uses the exists primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SymplecticPairingHalfLatticesEqProdPrimitive.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SymplecticPairingHalfLatticesEqProdPrimitive.lean#L50-L56

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicCharacterFactorPrimitiveOnIdempotentSumStatement
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralIffSelfDualTraceCharacterSplitPlacesStatement
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ToEAfOrientedHermitianFormEqTraceFrames
import Definitions.hex_ec.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SymplecticPairingHalfLatticesEqProdPrimitive
import Theorems.hex_c1.hex_1e.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_exists_primitive
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_91.hex_5e.Thm_GlobalTheory_BadShare_exists_primitive
import Theorems.hex_93.hex_08.Thm_GlobalTheory_MemN_SerInhab_exists_primitive
import Theorems.hex_c4.hex_9c.Thm_GlobalTheory_NoetherPrimitive_exists_primitive
import Theorems.hex_dc.hex_18.Thm_GlobalTheory_PrimitiveUnitProduct_exists_primitive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.FlatPairing

theorem GlobalTheory.FlatPairing.exists_primitive {E : Type} [Field E] [NumberField E] (PP : Pl E) :
    ∃ χ : AddChar (kP PP) ℂ, χ.IsPrimitive := by sorry
