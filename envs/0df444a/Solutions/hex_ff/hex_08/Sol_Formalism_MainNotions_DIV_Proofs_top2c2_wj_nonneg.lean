-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.top2c2_wj_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:52.682505+00:00
-- url     : https://prove2.me/submissions/1a48640e-b77a-4452-8240-0bae1f29b5f8

import Mathlib
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a9.hex_8b.Thm_Formalism_MainNotions_S_wj_ge
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_64.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___pos_6246db8a0cab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {D : D7} (L : SizeData₂ D) (j : ℕ) (τ : D.what₂.Tau) : 0 ≤ wj D j τ := by
  by_cases h : j - 1 < D.R.m
  · have hj1 : 1 ≤ max j 1 := le_max_right _ _
    have hj2 : max j 1 ≤ D.R.m := by omega
    have h' : max j 1 - 1 < D.R.m := by omega
    have key := S.wj_ge L τ (max j 1) hj1 hj2
    have hp := S.w''_pos L
    unfold wj at key ⊢
    rw [dif_pos h]
    rw [dif_pos h'] at key
    have hf : (⟨max j 1 - 1, h'⟩ : Fin D.R.m) = ⟨j - 1, h⟩ := Fin.ext (by show max j 1 - 1 = j - 1; omega)
    rw [hf] at key
    linarith
  · unfold wj; rw [dif_neg h]
end Formalism.MainNotions.DIV.Proofs
