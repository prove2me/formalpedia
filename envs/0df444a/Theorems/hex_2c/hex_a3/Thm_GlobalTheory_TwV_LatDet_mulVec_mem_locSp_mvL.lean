-- Prove2me | Theorems.hex_2c.hex_a3.Thm_GlobalTheory_TwV_LatDet_mulVec_mem_locSp_mvL
-- name    : GlobalTheory.TwV.LatDet.mulVec_mem_locSp_mvL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:47:14.752427+00:00
-- url     : https://prove2.me/theorems/2ca3ed4a-cf8f-56c6-95cc-4a77ddb192da
-- title:
--   Lat Det: mul Vec mem loc Sp mv L
-- statement:
--   The Lat Det construction uses the mul Vec mem loc Sp mv L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetOrthonormalCoordsMulBasisLocalUnit.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetOrthonormalCoordsMulBasisLocalUnit.lean#L55-L71

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocSpCompanEq
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitNatCastOfCoprimeLocal
import Definitions.hex_67.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetOrthonormalCoordsMulBasisLocalUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Matrix
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.LatDet

theorem GlobalTheory.TwV.LatDet.mulVec_mem_locSp_mvL {E W Qq : Type} [Field E] [NumberField E] [StarRing E] [CommRing W] [Field Qq] [Algebra W Qq]
    (ρ : E →+* Qq) {N : ℕ} (g : GL (Fin N) E) (L : Submodule (𝓞 E) (Fin N → E)) {z : Fin N → Qq}
    (hz : z ∈ locSp W ρ L) : (g.1.map ρ) *ᵥ z ∈ locSp W ρ (mvL g L) := by sorry
