-- Prove2me | solution 1 for Formalism.L2.SG.AllRowsOf.setting_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:10:37.202895+00:00
-- url     : https://prove2.me/submissions/f3cb1052-1235-441d-ae9b-d63730dfcc93

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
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
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.AllRowsOf
theorem _root_.solution {I : AutInst} {n₀ : ℕ} {A b : ℝ} {lam : NumberField.InfinitePlace I.F → Fin I.n → ℝ}
    {μf : Measure I.Gf} {g g₀ : ℕ} {e : I.Gf → ℂ} (hB : SetBase I n₀ A b lam g g₀) (hA : I.IsAdmIdem μf g g₀ e) :
    Formalism.MainNotions.PlaceDegreeData.HidaSetting I n₀ A b lam μf g g₀ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hB
  exact ⟨h1, h2, h3, h4, h5, h6, hA, h7, h8, h9, h10, h11⟩
end Formalism.L2.SG.AllRowsOf
