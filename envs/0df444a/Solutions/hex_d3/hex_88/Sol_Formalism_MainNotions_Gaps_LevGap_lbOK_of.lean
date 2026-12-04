-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.lbOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:52:39.240659+00:00
-- url     : https://prove2.me/submissions/426d7610-0651-4dea-b364-e97e8aefbb7c

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Theorems.hex_8f.hex_c3.Thm_Formalism_MainNotions_Gaps_LevGap_latT_finite
import Theorems.hex_62.hex_1e.Thm_Formalism_MainNotions_Gaps_LevGap_pz_ne_zero
import Theorems.hex_93.hex_e2.Thm_Formalism_MainNotions_Gaps_LevGap_latT_span
import Theorems.hex_fe.hex_9c.Thm_Formalism_MainNotions_Gaps_LevGap_latT_int
import Theorems.hex_db.hex_28.Thm_Formalism_MainNotions_Gaps_LevGap_latT_dual
import Theorems.hex_35.hex_36.Thm_Formalism_MainNotions_Gaps_LevGap_latT_index
import Theorems.hex_fc.hex_b9.Thm_Formalism_MainNotions_Gaps_LevGap_LbOf_eq_latT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {k : ℕ} (hk : 0 < k) (P : Par F E k) (hJ : P.J = 1) (hT : P.T ≠ 0)
    (hpz : (P.pz : E) * P.σ (P.pz : E) = (P.T : E)) : P.LbOK (Module.finrank ℚ E) := by
  have hL : P.Lb = latT (⟨0, hk⟩ : Fin k) P.pz := LbOf_eq_latT hk P.pz
  have hpz' : (P.pz : E) * (P.σ : E →+* E) (P.pz : E) = (P.T : E) := hpz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact latT_finite _ _
  · rw [hL]
    exact latT_span (pz_ne_zero _ hT hpz')
  · rw [hL, hJ]
    exact latT_int _ hpz'
  · rw [hL, hJ]
    exact latT_dual _ hpz'
  · rw [Par.Ld, hL, hJ]
    exact latT_index _ hT hpz'
end Formalism.MainNotions.Gaps.LevGap
