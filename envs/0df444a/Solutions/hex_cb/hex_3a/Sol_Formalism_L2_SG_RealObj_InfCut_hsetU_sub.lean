-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.hsetU_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:07:04.044206+00:00
-- url     : https://prove2.me/submissions/0ded24d3-0430-4ad2-ad37-0ecd0b34dabe

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u : D.what₂.Word) {h : X.B.I.Ginf} (hh : h ∈ HsetU X u) : h ∈ X.SinfU u := by
  intro v
  refine ⟨fun a => ?_, ?_⟩
  · have hv : uMat (h v) *ᵥ rv X.B.I v (X.eR a) = rv X.B.I v (X.eR a) :=
      hh v _ (Or.inl (Or.inl ⟨a, rfl⟩))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact (sub_eq_zero.mpr hv) ▸ Submodule.zero_mem _
  · have hv : uMat (h v) *ᵥ rv X.B.I v (X.zR u) = rv X.B.I v (X.zR u) := hh v _ (Or.inr rfl)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact (sub_eq_zero.mpr hv) ▸ Submodule.zero_mem _
end Formalism.L2.SG.RealObj.InfCut
