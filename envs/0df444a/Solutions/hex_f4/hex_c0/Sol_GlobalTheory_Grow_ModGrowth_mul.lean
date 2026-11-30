-- Prove2me | solution 1 for GlobalTheory.Grow.ModGrowth.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:05.558281+00:00
-- url     : https://prove2.me/submissions/093f4841-1b6f-4167-9643-ddb69da6eca8

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Theorems.hex_8b.hex_cb.Thm_GlobalTheory_Grow_modGrowth_iff_exp
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
variable {X : Type} [NormedAddCommGroup X]
variable {V W}
namespace GlobalTheory.Grow
namespace ModGrowth
theorem _root_.solution {f f' : GA D V → ℂ} (h : ModGrowth V f) (h' : ModGrowth V f') : ModGrowth V (f * f') := by
  obtain ⟨A, hA⟩ := modGrowth_iff_exp.1 h
  obtain ⟨B, hB⟩ := modGrowth_iff_exp.1 h'
  exact modGrowth_iff_exp.2 ⟨A + B, hA.mul hB⟩
end ModGrowth
end GlobalTheory.Grow
