-- Prove2me | solution 1 for ArcFlowBPP.property_1
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-11T00:31:10.065063+00:00
-- url     : https://prove2.me/submissions/19bbb73b-5d55-42cb-84ed-1e51f9983f5e

import Mathlib
import Definitions.hex_9f.hex_53.Def_ArcFlowBPP_LabelledGraph
import Definitions.hex_ea.hex_c0.Def_ArcFlowBPP_IsWalk
import Definitions.hex_75.hex_56.Def_ArcFlowBPP_IsAcyclic
import Definitions.hex_ef.hex_14.Def_ArcFlowBPP_IsArcFlowGraph
import Definitions.hex_98.hex_9f.Def_ArcFlowBPP_pattern
import Definitions.hex_21.hex_da.Def_ArcFlowBPP_pathPatterns
import Definitions.hex_d6.hex_73.Def_ArcFlowBPP_RemovalClosed
import Definitions.hex_c4.hex_22.Def_ArcFlowBPP_FlowConservation
import Definitions.hex_a5.hex_47.Def_ArcFlowBPP_labelFlow
import Definitions.hex_c6.hex_42.Def_ArcFlowBPP_ArcFlowFeasible
import Definitions.hex_60.hex_0d.Def_ArcFlowBPP_coverage
import Definitions.hex_ad.hex_99.Def_ArcFlowBPP_numRolls
import Definitions.hex_20.hex_81.Def_ArcFlowBPP_GGFeasible
import Definitions.hex_33.hex_26.Def_ArcFlowBPP_afIP
import Definitions.hex_6c.hex_66.Def_ArcFlowBPP_afLP
import Definitions.hex_ef.hex_2b.Def_ArcFlowBPP_ggIP
import Definitions.hex_09.hex_ba.Def_ArcFlowBPP_ggLP
import Theorems.hex_3a.hex_07.Thm_ArcFlowBPP_af_to_gg
import Theorems.hex_a4.hex_d1.Thm_ArcFlowBPP_exact_cover_of_cover
import Theorems.hex_a5.hex_0c.Thm_ArcFlowBPP_gg_exact_to_af

open ArcFlowBPP

theorem solution {m : ℕ} {V A : Type*} [Fintype A] [DecidableEq V] (G : LabelledGraph m V A)
    (hG : IsArcFlowGraph G) (hP : RemovalClosed (pathPatterns G)) (b : Fin m → ℕ)
    (J : Finset (Fin m)) :
    afIP G b J = ggIP (pathPatterns G) b ∧ afLP G b J = ggLP (pathPatterns G) b := by
  constructor
  · apply le_antisymm
    · unfold ggIP
      refine le_iInf fun x => le_iInf fun hx => ?_
      obtain ⟨x', hfeas, hcov, hroll⟩ := (exact_cover_of_cover (pathPatterns G) hP b).1 x hx
      obtain ⟨f, hf⟩ := (gg_exact_to_af G b J).1 x' hfeas.1 hcov
      have h : afIP G b J ≤ ((numRolls x' : ℕ) : ℕ∞) := by
        unfold afIP
        exact iInf_le_of_le f (iInf_le_of_le (numRolls x') (iInf_le_of_le hf le_rfl))
      exact h.trans (Nat.cast_le.2 hroll)
    · unfold afIP
      refine le_iInf fun f => le_iInf fun z => le_iInf fun hf => ?_
      obtain ⟨x, hx, hr⟩ := (af_to_gg G hG b J).1 f z hf
      unfold ggIP
      exact iInf_le_of_le x (iInf_le_of_le hx (le_of_eq (by rw [hr])))
  · apply le_antisymm
    · unfold ggLP
      refine le_iInf fun x => le_iInf fun hx => ?_
      obtain ⟨x', hfeas, hcov, hroll⟩ := (exact_cover_of_cover (pathPatterns G) hP b).2 x hx
      obtain ⟨f, hf⟩ := (gg_exact_to_af G b J).2 x' hfeas.1 hfeas.2.2 hcov
      have h : afLP G b J ≤ ((numRolls x' : ℝ) : EReal) := by
        unfold afLP
        exact iInf_le_of_le f (iInf_le_of_le (numRolls x') (iInf_le_of_le hf le_rfl))
      exact h.trans (EReal.coe_le_coe_iff.2 hroll)
    · unfold afLP
      refine le_iInf fun f => le_iInf fun z => le_iInf fun hf => ?_
      obtain ⟨x, hx, hr⟩ := (af_to_gg G hG b J).2 f z hf
      unfold ggLP
      exact iInf_le_of_le x (iInf_le_of_le hx (le_of_eq (by rw [hr])))
