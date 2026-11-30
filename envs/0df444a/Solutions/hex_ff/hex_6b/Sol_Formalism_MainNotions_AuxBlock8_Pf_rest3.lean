-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.rest3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:39.887911+00:00
-- url     : https://prove2.me/submissions/d9c7fb82-b0c1-4c3d-9dae-14385b3654c2

import Definitions.hex_fa.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_RemainingCountingStatement
import Definitions.hex_59.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_GainBoundAllAddOneOfGainBoundAllRequired
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_3b.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_LatticeChainSuccOfPartial
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
import Definitions.hex_b7.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarFam
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Theorems.hex_48.hex_1a.Thm_Formalism_MainNotions_AuxBlock8_Pf_bo_nonneg
import Theorems.hex_5d.hex_a3.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_latticeChain_succ_of_partial
import Theorems.hex_be.hex_fb.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_prime_sum_facts_along_family
import Theorems.hex_6c.hex_35.Thm_Formalism_MainNotions_AuxBlock8_Pf_second_estimate_and_mean_along_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf
private theorem eventually_adm_of_admFam {eps : ℝ} (Fm : FamP eps) {K : Consts}
    {X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i)} {Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i)}
    {C31 Ce Cm : ℝ} (hA : AdmFam Fm K X Y C31 Ce Cm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x ∧
      ∀ i : Fm.Ix x, admitted (Fm.D x i) (Fm.L x i) (X x i) (Y x i) K ⟨C31, Ce, Cm, 1⟩ := by
  obtain ⟨x0, -, h⟩ := hA 1 one_pos
  refine ⟨max x0 (Fm.x1 + 1), fun x hx => ⟨?_, h x (le_trans (le_max_left _ _) hx)⟩⟩
  have := le_trans (le_max_right _ _) hx
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : FamilyFifthBound Fm := by
  intro K hK C31 Ce Cm _ _ hCm C hC X Y hA
  obtain ⟨x1, h1⟩ := eventually_adm_of_admFam Fm hA
  obtain ⟨x2, h2⟩ := second_estimate_and_mean_along_family Fm K hK C31 Ce Cm hCm X Y hA
  obtain ⟨x3, h3⟩ := G5.prime_sum_facts_along_family Fm K hK C31 Ce Cm C hC X Y hA
  refine ⟨max x1 (max x2 x3), fun x hx i hG => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxp, hadm⟩ := h1 x hx1
  obtain ⟨-, a2, a3, a4, -⟩ := hadm i
  exact G5.latticeChain_succ_of_partial (X x i) K hK (Fm.params x hxp i) C _ hC (bo_nonneg _ _) hG (h2 x hx2 i).2.1
    a2 a3 a4 (h3 x hx3 i)
end Formalism.MainNotions.AuxBlock8.Pf
