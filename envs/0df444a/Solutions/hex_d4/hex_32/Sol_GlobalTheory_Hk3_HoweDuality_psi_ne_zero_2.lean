-- Prove2me | solution 2 for GlobalTheory.Hk3.HoweDuality.psi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:23:53.910983+00:00
-- url     : https://prove2.me/submissions/dfde8dd4-c025-4102-b79a-5ed439981b84

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_b5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FixedMemOfOrbitHeightStatement
import Definitions.hex_95.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependentStatement
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexIntegralTranslationInvarianceStatement
import Definitions.hex_0d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntGramOfFixedStatement
import Definitions.hex_69.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjugateModelExtremalDualParameterStatement
import Definitions.hex_fe.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjointStatement
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoMemOfMkEq
import Theorems.hex_55.hex_c6.Thm_GlobalTheory_Hk3_HoweFix_addChar_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweDuality
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem _root_.solution (ψ : AddChar L ℂ) (a : L) : ψ a ≠ 0 := by
  first
  | exact (GlobalTheory.Hk3.HoweFix.addChar_ne_zero ψ a)
  | (intros; exact (GlobalTheory.Hk3.HoweFix.addChar_ne_zero ψ a))
  | (apply GlobalTheory.Hk3.HoweFix.addChar_ne_zero <;> first | assumption | infer_instance)
