-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf.gamIsom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:03:07.15137+00:00
-- url     : https://prove2.me/submissions/0b368ffe-8391-4a1e-94dd-a155a441fb49

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Theorems.hex_c8.hex_71.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_matE_incl
import Theorems.hex_26.hex_96.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_matE_isom
import Theorems.hex_b3.hex_8e.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_inclE_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
theorem _root_.solution (u : D.what₂.Word) (g : Gam X u) :
    ∃ γ : (VS D).V ≃ₗ[D.host.E] (VS D).V, γ ∈ stabF D (X.Fu u) ∧
      ∀ y, incl X.B.I (X.crd (γ y)) = X.B.I.fmat (g : X.B.I.GA).2 *ᵥ incl X.B.I (X.crd y) := by
  obtain ⟨hGF, hH⟩ := Subgroup.mem_inf.1 g.2
  have hGF' : (g : X.B.I.GA) ∈ X.B.I.GFset := hGF
  obtain ⟨M, hM, -, hf⟩ := hGF'
  have hfin := (Subgroup.mem_prod.1 hH).2
  have hincl : ∀ y, incl X.B.I (X.crd (matE X M y)) = X.B.I.fmat (g : X.B.I.GA).2 *ᵥ incl X.B.I (X.crd y) :=
    fun y => by rw [matE_incl, hf]
  have hfix : ∀ y, X.crd y ∈ fixSet X u → matE X M y = y := by
    intro y hy
    have h1 : incl X.B.I (X.crd (matE X M y)) = incl X.B.I (X.crd y) := by
      rw [hincl]
      exact hfin _ hy
    apply X.bas.equivFun.injective
    funext i
    exact X.ιE.symm.injective (inclE_inj X (congrFun h1 i))
  refine ⟨matE X M, ⟨matE_isom X M hM, fun j => ?_, ?_⟩, hincl⟩
  · unfold Formalism.MainNotions.S.FlagG.Xa
    rw [Submodule.map_span, Set.image_image]
    congr 1
    apply Set.image_congr
    intro a _
    rw [X.Fu_e u]
    exact hfix _ (Or.inl (Or.inl ⟨a, rfl⟩))
  · show matE X M (X.Fu u).z = (X.Fu u).z
    rw [X.flagZVector u]
    exact hfix _ (Or.inr rfl)
end Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
