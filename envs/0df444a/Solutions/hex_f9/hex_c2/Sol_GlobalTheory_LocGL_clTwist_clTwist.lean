-- Prove2me | solution 1 for GlobalTheory.LocGL.clTwist_clTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:25:22.905241+00:00
-- url     : https://prove2.me/submissions/dc607fb1-7ff7-4d52-b0a6-ac2ee558fd6b

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_LocGL_clTwist_cl
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [IsTopologicalGroup G]
namespace GlobalTheory.LocGL
theorem _root_.solution (c : IrrCl G) (χ ψ : G →* ℂˣ) (hχ : IsSmoothChar χ) (hψ : IsSmoothChar ψ) :
    clTwist (clTwist c χ hχ) ψ hψ = clTwist c (χ * ψ) (hχ.mul hψ) := by
  rw [clTwist.eq_1 c, clTwist_cl]
  refine IrrRep.cl_eq_iff.2 ⟨?_⟩
  show (twist (twist c.rep.ρ χ) ψ).Equiv (twist c.rep.ρ (χ * ψ))
  rw [twist_twist, mul_comm]
  exact .refl _
end GlobalTheory.LocGL
