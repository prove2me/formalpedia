-- Prove2me | solution 1 for Formalism.L2.SG.AllRowsOf.levelSubgroup_unipotent_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:52:13.037728+00:00
-- url     : https://prove2.me/submissions/4b8824d3-d38d-471e-93e4-f64f7fbb8b58

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Theorems.hex_42.hex_90.Thm_Formalism_L2_SG_Pf_BunEx_unipotence_mod_g
import Theorems.hex_df.hex_10.Thm_Formalism_L2_SG_Pf_RowDictPf_level_ne_zero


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
open Matrix
open scoped TensorProduct
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.AllRowsOf
theorem _root_.solution {g₀ : ℕ} (hg₀ : g₀ ∣ X.B.g) {x : X.B.I.Gf} (hx : x ∈ K2set X.B.I X.B.g X.e0 X.z0 X.bw) :
    X.B.I.UnipMod g₀ x := by
  have hn : 2 * D.R.rS + D.R.k + 1 ≤ X.B.I.n := by rw [X.n_eq, Formalism.MainNotions.S.dimS_eq]
  exact Formalism.L2.SG.Pf.BunEx.unipotence_mod_g X.B.I X.B.g g₀ X.e0 X.f0 X.z0 X.bw X.bwd X.ew
    (Nat.pos_of_ne_zero (level_ne_zero X)) hg₀ hn X.vectorsInLattice X.gramIntegral X.formsAtZero X.weightVectorsIntegral X.ew_idem X.ew_orth X.ew_int
    X.bw_w X.bwd_w X.bw_dual X.latticeSpan x hx
end Formalism.L2.SG.AllRowsOf
