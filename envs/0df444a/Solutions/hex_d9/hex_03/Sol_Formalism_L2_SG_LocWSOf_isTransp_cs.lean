-- Prove2me | solution 1 for Formalism.L2.SG.LocWSOf.isTransp_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:03:17.842218+00:00
-- url     : https://prove2.me/submissions/c822fc6b-298b-4d7f-819b-fad1d99b1502

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Theorems.hex_4f.hex_40.Thm_Formalism_L2_SG_LocWSOf_isTransp_iff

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
namespace Formalism.L2.SG.LocWSOf
theorem _root_.solution {D : D7} {X : HidaSetting D} {θ : ℝ} (h : TorTie X) (C : Choice X θ) (τ : D.what₂.Tau) :
    Formalism.L2.SG.RealObj.IsTransp X (vOf X τ) (((D.host.g 0 * D.host.g 1 : ℕ) : ℝ)) D.R.k D.R.rS (Qcs C τ) (Qics C τ) :=
  (isTransp_iff X (vOf X τ) _ D.R.k D.R.rS (Qcs C τ) (Qics C τ)).2 (h (vOf X τ) (C.Q τ) (C.Qi τ) (C.isT τ))
end Formalism.L2.SG.LocWSOf
