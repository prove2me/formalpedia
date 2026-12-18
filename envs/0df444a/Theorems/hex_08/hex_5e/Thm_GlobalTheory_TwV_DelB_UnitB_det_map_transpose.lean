-- Prove2me | Theorems.hex_08.hex_5e.Thm_GlobalTheory_TwV_DelB_UnitB_det_map_transpose
-- name    : GlobalTheory.TwV.DelB.UnitB.det_map_transpose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:28:12.414141+00:00
-- url     : https://prove2.me/theorems/085e7463-6fce-5931-ba7e-c6d193c9ff72
-- title:
--   Unit B: det map transpose
-- statement:
--   The Unit B construction uses the det map transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalSpaceGramTransform.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalSpaceGramTransform.lean#L12-L15

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_82.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetOrthonormalCoordsMulBasisLocalUnitStatement
import Definitions.hex_5f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormCmEmbeddingNormOneLocalUnitEqOneStatement
import Definitions.hex_5b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalSpaceGramTransform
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
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelB.UnitB

theorem GlobalTheory.TwV.DelB.UnitB.det_map_transpose {E : Type} [CommRing E] (σ : E →+* E) {N : ℕ} (M : Matrix (Fin N) (Fin N) E) :
    ((M.map σ)ᵀ).det = σ M.det := by sorry
