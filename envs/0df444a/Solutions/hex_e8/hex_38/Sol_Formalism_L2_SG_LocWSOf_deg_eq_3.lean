-- Prove2me | solution 3 for Formalism.L2.SG.LocWSOf.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:46:32.526493+00:00
-- url     : https://prove2.me/submissions/d85b9ef5-023d-462e-aed2-77ce23357257

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
theorem solution {C : Choice X θ} (hB : WuBessel C) (u u' : D.what₂.Word) (τ : D.what₂.Tau) :
    (locS hB u u' τ).deg = D.dsig τ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold locS; try unfold deg; try unfold D.dsig; first | rfl | ring | abel | norm_num | simp_all | grind)
