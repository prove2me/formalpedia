-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.cg_D_of_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:07:03.810942+00:00
-- url     : https://prove2.me/submissions/0528e6e4-2a66-46e4-a98e-e1f5e8cb3d71

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Definitions.hex_e8.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseCong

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
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB
variable {R : Type*} [CommRing R] (O : Subring R)
variable {O} {α β γ : Type*}
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution {m k : ℕ} {A A' : Matrix α β R} (hA : cg_D O m A) (h : cg_C O k (A' - A)) :
    cg_D O m A' := by
  intro i j
  obtain ⟨s, hs, e1⟩ := h i j
  have e2 : A' i j = A i j + k * s := by rw [← e1, Matrix.sub_apply]; ring
  rw [e2, mul_add, ← mul_assoc]
  exact add_mem (hA i j) (mul_mem (mul_mem (natCast_mem _ m) (natCast_mem _ k)) hs)
end Formalism.L2.SG.Pf.SlabNDensePf
