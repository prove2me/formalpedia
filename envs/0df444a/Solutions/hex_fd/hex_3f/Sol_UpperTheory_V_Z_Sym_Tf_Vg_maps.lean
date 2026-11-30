-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.Vg_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:32.376775+00:00
-- url     : https://prove2.me/submissions/95c51d32-fc56-4702-9245-bcb8647c9874

import Mathlib
import Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution {u : Λ → End ℂ M} (hc : ∀ a b, Commute (u a) (u b)) (a : Λ) (χ : Λ → ℂ) : Set.MapsTo (u a) (Vg u χ) (Vg u χ) := by
  intro v hv
  simp only [Vg, SetLike.mem_coe, Submodule.mem_iInf] at hv ⊢
  intro b
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (hc b a) (χ b) (hv b)
end UpperTheory.V.Z.Sym.Tf
