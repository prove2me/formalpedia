-- Prove2me | solution 1 for PositivityTheory.Xgf.EigenspaceComposition.mem_eigSp_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:59:51.387318+00:00
-- url     : https://prove2.me/submissions/03ec9f2f-0972-4c15-a3e9-ce0b38c89e06

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
import Theorems.hex_ff.hex_6e.Thm_PositivityTheory_Xgf_EigenspaceComposition_mem_eigSp
import Theorems.hex_8e.hex_2a.Thm_PositivityTheory_Xgf_EigenspaceComposition_comp_smul
import Theorems.hex_92.hex_44.Thm_PositivityTheory_Xgf_EigenspaceComposition_comp_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition
open GlobalTheory.CompanionTheory.Ar
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {N : ℕ} {O : Type} [CommRing O]
  (ρ : O →+* Module.End F (Fin N → F)) (ρ' : O →+* Module.End F' (Fin N → F')) (τ : O →+* F)
variable {f ρ ρ' τ}
namespace PositivityTheory.Xgf.EigenspaceComposition
theorem _root_.solution (hρ : ∀ a u, ρ' a (f ∘ u) = f ∘ ρ a u) (w : Fin N → F) :
    f ∘ w ∈ eigSp ρ' (f.comp τ) ↔ w ∈ eigSp ρ τ := by
  rw [mem_eigSp, mem_eigSp]
  refine forall_congr' fun a => ?_
  rw [hρ, RingHom.comp_apply, ← comp_smul]
  exact (comp_inj f).eq_iff
end PositivityTheory.Xgf.EigenspaceComposition
