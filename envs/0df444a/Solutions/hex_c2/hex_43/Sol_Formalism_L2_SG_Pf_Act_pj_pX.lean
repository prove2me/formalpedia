-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.pj_pX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:46.556159+00:00
-- url     : https://prove2.me/submissions/891d32dd-57df-4280-9cc6-e96af2f45a30

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Theorems.hex_d6.hex_7a.Thm_Formalism_L2_SG_Pf_Act_pY_pX
import Theorems.hex_25.hex_b9.Thm_Formalism_L2_SG_Pf_Act_pX_pX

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V)
variable {e f}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hee hef
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (v : S.V) : pj e f (pX e f v) = 0 := by
  rw [pj_eq, pX_pX hef, pY_pX hee]; abel
end Formalism.L2.SG.Pf.Act
