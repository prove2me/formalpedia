-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.Mf_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:46.393859+00:00
-- url     : https://prove2.me/submissions/9d9ec6cc-39bb-4dbd-b95d-0bf165c28084

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Theorems.hex_de.hex_4f.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_JBf__mul_d8a6a79c57c0
import Theorems.hex_7f.hex_49.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mf_mul
import Theorems.hex_0a.hex_bb.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mf_one
import Theorems.hex_02.hex_1c.Thm_Formalism_L2_SG_Pf_SlabNDensePf_Mf_unitary
import Theorems.hex_d8.hex_f1.Thm_Formalism_L2_SG_Pf_Unip_sharp_mul_self
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {D : D7} (X : HidaSetting D)
attribute [local instance] starRA
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution (x : X.B.I.Gf) : Mf X x⁻¹ = sharp (JBf X) (JBf' X) (Mf X x) := by
  have h1 : Mf X x * Mf X x⁻¹ = 1 := by rw [← Mf_mul, mul_inv_cancel, Mf_one]
  have h2 := sharp_mul_self (JBf'_mul X) (Mf_unitary X x)
  calc Mf X x⁻¹ = (sharp (JBf X) (JBf' X) (Mf X x) * Mf X x) * Mf X x⁻¹ := by rw [h2, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
end Formalism.L2.SG.Pf.SlabNDensePf
