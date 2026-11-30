-- Prove2me | solution 1 for MassDataIdxSteps.splitTheta_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:35.984131+00:00
-- url     : https://prove2.me/submissions/00c2ed39-e345-49d1-8aa7-039461984d0c

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfParts
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Theorems.hex_64.hex_28.Thm_MassDataIdxSplit_phi_bijective
import Theorems.hex_67.hex_5a.Thm_MassDataIdxSplit_phi_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
namespace MassDataIdxSteps
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (p : TypX X) (h : EmbP X p) :
    ∃ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p, IsSplitEquiv X p θ := by
  obtain ⟨ι⟩ := h
  have hσ : ∀ x, X.B.I.cm.sig (X.B.I.cm.sig x) = x := fun x => star_star x
  have h2 : Module.finrank X.B.I.F X.B.I.E = 2 := X.B.I.cm.deg2
  have hex : ∃ a, X.B.I.cm.sig a ≠ a := by
    by_contra hne
    push_neg at hne
    have htop : (⊥ : Subalgebra X.B.I.F X.B.I.E) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => Algebra.mem_bot.mpr ?_
      obtain ⟨y, hy⟩ := (X.B.I.cm.fixed x).1 (hne x)
      exact ⟨y, hy⟩
    have := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp htop
    omega
  obtain ⟨a, ha⟩ := hex
  exact ⟨AlgEquiv.ofBijective (MassDataIdxSplit.phi X.B.I.cm.sig ι)
    (MassDataIdxSplit.phi_bijective _ ι h2 a ha), fun t => MassDataIdxSplit.phi_sig _ hσ ι t⟩
end MassDataIdxSteps
