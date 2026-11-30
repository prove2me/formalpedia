-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift.twist_liftFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:06.045253+00:00
-- url     : https://prove2.me/submissions/fa5156af-9fb3-4ddf-a5a5-df3ecf92ad9d

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_86.hex_1b.Thm_GlobalTheory_LFun_twist_add
import Theorems.hex_a3.hex_42.Thm_GlobalTheory_LFun_twist_segFam
import Theorems.hex_16.hex_4e.Thm_GlobalTheory_LFun_twist_twist
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
open scoped TensorProduct Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
theorem _root_.solution (c : Fam E) (m x : HeightOneSpectrum (𝓞 E) → ℂˣ) (t : ℕ) :
    twist (liftFam c m x t) x⁻¹ = twist c m⁻¹ + segFam 1 t := by
  rw [liftFam, twist_add, twist_twist, twist_segFam, inv_mul_cancel_left, inv_mul_cancel]
end GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
