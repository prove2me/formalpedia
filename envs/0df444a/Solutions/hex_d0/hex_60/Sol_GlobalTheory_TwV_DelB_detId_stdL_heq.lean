-- Prove2me | solution 1 for GlobalTheory.TwV.DelB.detId_stdL_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:53:22.450886+00:00
-- url     : https://prove2.me/submissions/159c0d2e-0bfc-455b-bdab-097e8eb4f675

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeterminantIdealCharacterClassLatticeEqStatement
import Definitions.hex_55.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharDeterminantIdealUnitarySmulSelfDualStatement
import Definitions.hex_e9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeTranslateEqImageClassLatticeStatement
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterDetIdealKernelLatticeLatticeTuple
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
namespace GlobalTheory.TwV.DelB
theorem _root_.solution (D : D7) {n n' : ℕ} (h : n = n') {L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin n' → D.host.E)} (hL : HEq L L') :
    TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n) L = TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n') L' := by
  subst h
  cases hL
  rfl
end GlobalTheory.TwV.DelB
