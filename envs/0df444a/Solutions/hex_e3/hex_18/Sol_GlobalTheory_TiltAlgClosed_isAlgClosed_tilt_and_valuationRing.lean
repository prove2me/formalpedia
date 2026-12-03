-- Prove2me | solution 1 for GlobalTheory.TiltAlgClosed.isAlgClosed_tilt_and_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:20:47.195606+00:00
-- url     : https://prove2.me/submissions/a0e5fbf1-edbd-492c-b859-30a870377158

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Theorems.hex_dc.hex_c8.Thm_GlobalTheory_TiltAlgClosed_exists_root_preTilt
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_TiltAlgClosed_isAlgClosed_of_monic_root
import Theorems.hex_0b.hex_7c.Thm_GlobalTheory_TiltAlgClosed_dvd_total_preTilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Ideal
open GlobalTheory GlobalTheory.TiltAlgClosed
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
namespace GlobalTheory.TiltAlgClosed
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime], IsAlgClosed (Cb l) ∧ ValuationRing (OCb l) := by
  intro l _
  refine ⟨isAlgClosed_of_monic_root (OCb l) (Cb l) fun P hP hd =>
    exists_root_preTilt (PadicComplex l) hP hd, ?_⟩
  haveI : IsAdicComplete (span {((l : ℕ) : OC l)}) (OC l) := by
    open scoped Formalism.Per in infer_instance
  rw [ValuationRing.iff_dvd_total]
  exact ⟨fun x y => dvd_total_preTilt x y⟩
end GlobalTheory.TiltAlgClosed
