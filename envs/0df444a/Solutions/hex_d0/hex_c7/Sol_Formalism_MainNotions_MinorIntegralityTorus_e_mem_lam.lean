-- Prove2me | solution 1 for Formalism.MainNotions.MinorIntegralityTorus.e_mem_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:20.531798+00:00
-- url     : https://prove2.me/submissions/a3ffe1ed-a8fb-4f77-9718-0669e9bab72f

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
import Theorems.hex_8b.hex_0d.Thm_Formalism_MainNotions_MinorIntegralityTorus_e_mem_XS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.MinorIntegralityTorus
theorem _root_.solution {T : D.host.E} (Λ : Submodule (𝓞 D.host.E) (hS D).V) (F : LFlag (hS D) D.R.rS T)
    (hX : XLam Λ F = XS D F.fl) (a : Fin D.R.rS) : F.fl.e a ∈ Λ := by
  unfold XLam at hX
  have h := e_mem_XS D F.fl a
  rw [← hX] at h
  exact (Submodule.mem_inf.mp h).1
end Formalism.MainNotions.MinorIntegralityTorus
