-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.SI_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:40.23214+00:00
-- url     : https://prove2.me/submissions/248d1e45-4bb8-4388-af4f-26363b3a27a7

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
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
theorem _root_.solution {f : W.Forms} (hf : f ∈ SI W) : ∀ la (y : W.Pt la), 0 ≤ W.vAt la y f := by
  unfold SI at hf
  induction hf using AddSubmonoid.closure_induction with
  | mem x hx => exact hx.2
  | zero => intro la y; rw [W.vAt_zero]; exact le_top
  | add x y _ _ hx hy => intro la z; exact (le_min (hx la z) (hy la z)).trans (W.vAt_add la z x y)
end Formalism.MainNotions.ThetaNormsAndLinks
