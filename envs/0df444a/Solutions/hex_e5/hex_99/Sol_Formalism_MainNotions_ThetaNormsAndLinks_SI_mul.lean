-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.SI_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:18.508789+00:00
-- url     : https://prove2.me/submissions/ad006d53-f800-423e-83a7-1b25f58c97b6

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_81.hex_a0.Thm_Formalism_MainNotions_ThetaNormsAndLinks_HomI_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (W : WeightAlgebra.PJ D B P j)
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution {f g : W.Forms} (hf : HomI W f) (hg : g ∈ SI W) : f * g ∈ SI W := by
  unfold SI at *
  induction hg using AddSubmonoid.closure_induction with
  | mem x hx => exact AddSubmonoid.subset_closure (HomI_mul W hf hx)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
end Formalism.MainNotions.ThetaNormsAndLinks
