-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.linT_cM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:02.630981+00:00
-- url     : https://prove2.me/submissions/407135bb-51de-46a7-9c9f-036a70fcb5f4

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_5f.hex_c1.Thm_Formalism_MainNotions_S_Gauge_realV_mem_of_inG
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution {ε : Fin n → Bool} {X : MxC n} (h : Formalism.REAL.inG ε X) : linT ε (cM ε X) = X := by
  have hm := realV_mem_of_inG h
  have hc : cM ε X = (obG ε).repr ⟨realV X, hm⟩ := by
    show (obG ε).repr ((gLie ε).orthogonalProjectionOnto (realV X)) = _
    rw [show (gLie ε).orthogonalProjectionOnto (realV X) = ⟨realV X, hm⟩ from
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨realV X, hm⟩ : gLie ε)]
  rw [hc, linT_apply, LinearIsometryEquiv.symm_apply_apply]
  exact unrealify_realify X
end Formalism.MainNotions.S.Gauge
