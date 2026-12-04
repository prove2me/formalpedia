-- Prove2me | solution 1 for Formalism.L2.Ker.hecke_character_local_behaviour
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:32:01.770689+00:00
-- url     : https://prove2.me/submissions/7be93130-5777-4e42-8109-1b56f21dcc57

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Theorems.hex_5f.hex_10.Thm_Formalism_L2_Ker_hk_tame
import Theorems.hex_c2.hex_c0.Thm_Formalism_L2_Ker_hk_unr
import Theorems.hex_99.hex_4a.Thm_Formalism_L2_Ker_hk_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Ker
theorem _root_.solution : HLoc := fun _ _ _ χ _ =>
  ⟨fun h a ha => hk_tame χ h a ha, fun h a ha => hk_unr χ h a ha, fun h a ha => hk_unif χ h a ha⟩
end Formalism.L2.Ker
