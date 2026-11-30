-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.clozelCohomological_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:37.748434+00:00
-- url     : https://prove2.me/submissions/32393f00-1b10-4aeb-8815-a1b596c0564f

import Definitions.hex_9f.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_StepFormula
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (h1 : KType) (h2 : KData) (h3 : GKData) (h4 : WhitLie) (h5 : CharInt) (h6 : UnitTw)
    (h7 : Coef) (h8 : Kuga) : GlobalTheory.Published.ClozelCohomological := by
  intro E _ _ _ a ha π hr
  obtain ⟨hK, hc⟩ := h2 E a
  obtain ⟨ℓ, hℓ, hw⟩ := h4 E a π
  obtain ⟨l, hl, hch⟩ := h5 E a π hr
  obtain ⟨s, hs⟩ := h1 a ha π.V (E →+* ℂ) (Kinf E a) _ _ _ _ hK (h3 E a π) l hl hch ℓ hℓ hw
  obtain ⟨Ξ, q, ω, hΞ, hω, h0⟩ := h7 E a π l s hch hs
  exact ⟨Ξ, h8 E a π Ξ (h6 E a ha π) hΞ q ω hω h0⟩
end PositivityTheory.Rg.Cz
