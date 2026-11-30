-- Prove2me | solution 1 for Formalism.L2.Host.isPsi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:47:57.165505+00:00
-- url     : https://prove2.me/submissions/dcb33526-3119-4b69-8f0e-a2947f78cb28

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_66.hex_e1.Thm_Formalism_L2_Host_isClsF_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
namespace Formalism.L2.Host
theorem _root_.solution (l : ℕ) : IsPsi (H := H) l ∅ (1 : HChar H.E) where
  ord := ⟨0, one_pow _⟩
  triv := isClsF_one.triv
  tame := fun _ _ _ _ => rfl
  ram := fun v => ⟨fun _ => Finset.notMem_empty v, fun _ _ _ => rfl⟩
  atl := fun _ _ _ => rfl
  split := fun _ hv => absurd hv (Finset.notMem_empty _)
end Formalism.L2.Host
