-- Prove2me | solution 1 for GlobalTheory.HeckeGal.Model.absPow_isAbsPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:35:48.456597+00:00
-- url     : https://prove2.me/submissions/a2e328c2-dfbf-4bd2-923f-d1a53eb0d1e8

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Theorems.hex_70.hex_6c.Thm_GlobalTheory_Mem_Chr_CharModel_absChar_isAbsPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HeckeGal.Model
theorem _root_.solution (s : ℝ) : (absPow E s).IsAbsPow s :=
  GlobalTheory.Mem.Chr.CharModel.absChar_isAbsPow (F := E) s
end GlobalTheory.HeckeGal.Model
