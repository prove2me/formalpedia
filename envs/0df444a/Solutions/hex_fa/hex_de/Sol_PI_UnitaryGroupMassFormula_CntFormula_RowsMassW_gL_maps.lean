-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:44.34116+00:00
-- url     : https://prove2.me/submissions/27ed0b49-2e72-4742-9780-3638f23cd0f5

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_50.hex_c9.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_X
import Theorems.hex_58.hex_4f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_perpf
import Theorems.hex_95.hex_75.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_span
import Theorems.hex_22.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem
import Theorems.hex_1a.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_perp_sub_xc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {f f' : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ f) (hs' : IsSplitF F0 Λ' f')
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) (hu' : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ')
    (hX : ∀ x, x ∈ F0.X → (x ∈ Λ ↔ x ∈ Λ'))
    (σ : WbQ D F0 ≃ₗ[D.host.E] WbQ D F0) (hM : Formalism.HermitianLatticesTheory.gmap σ (Mof D F0 Λ) = Mof D F0 Λ') :
    ∀ v ∈ Λ, gL (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) hs.1 hs'.1 v ∈ Λ' := by
  intro v hv
  obtain ⟨x, u, y, hxΛ, hxX, huΛ, hue, huf, hyΛ, hyS, rfl⟩ := hs.2.2 v hv
  rw [map_add, map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [gL_X _ hs.1 hs'.1 hxX]
    exact (hX x hxX).1 hxΛ
  · rw [gL_perpf _ hs.1 hs'.1 hue huf]
    have hm : (Submodule.Quotient.mk ⟨u, mem_perp_of F0 hue⟩ : WbQ D F0) ∈ Mof D F0 Λ :=
      Submodule.mem_map.2 ⟨⟨u, mem_perp_of F0 hue⟩, huΛ, rfl⟩
    have hm' : σ (Submodule.Quotient.mk ⟨u, mem_perp_of F0 hue⟩) ∈ Mof D F0 Λ' := by
      rw [← hM]
      exact Submodule.mem_map.2 ⟨_, hm, rfl⟩
    obtain ⟨w, hw, hwm⟩ := Submodule.mem_map.1 hm'
    have hw' : (w : (VS D).V) ∈ Λ' := hw
    rw [LinearEquiv.coe_coe, ← hwm]
    exact (perp_sub_xc hs' hw' w.2).1
  · rw [gL_span _ hs.1 hs'.1 hyS]
    exact yc_mem hs' hu hu' (fun x hx hxX => (hX x hxX).2 hx) hyΛ
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
