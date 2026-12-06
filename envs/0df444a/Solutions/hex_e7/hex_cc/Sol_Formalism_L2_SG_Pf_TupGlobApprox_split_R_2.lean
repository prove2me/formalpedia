-- Prove2me | solution 2 for Formalism.L2.SG.Pf.TupGlobApprox.split_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:11.697242+00:00
-- url     : https://prove2.me/submissions/c3b3b4fe-c53c-4416-b2a6-5d1b64c7c30c

import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsLoOfIntLow
import Definitions.hex_4a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_P2MemZ2OfMemZ2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount ValuativeRel
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {Fp : Type*} [Field Fp] (O : Subring Fp) {q : Fp} (hq : q ∈ O) {x₁ x₂ d : Fp} (hd : d ∈ O)
    (h1 : x₁ - d ∈ lat O q) (h2 : x₂ - d ∈ lat O q) : x₁ ∈ O ∧ x₂ ∈ O ∧ ∃ t ∈ O, x₁ - x₂ = q * t := by
  obtain ⟨y₁, hy₁, e₁⟩ := h1
  obtain ⟨y₂, hy₂, e₂⟩ := h2
  have f₁ : x₁ = d + q * y₁ := by rw [← e₁]; ring
  have f₂ : x₂ = d + q * y₂ := by rw [← e₂]; ring
  refine ⟨?_, ?_, y₁ - y₂, O.sub_mem hy₁ hy₂, by rw [f₁, f₂]; ring⟩
  · rw [f₁]; exact O.add_mem hd (O.mul_mem hq hy₁)
  · rw [f₂]; exact O.add_mem hd (O.mul_mem hq hy₂)
end Formalism.L2.SG.Pf.TupGlobApprox
