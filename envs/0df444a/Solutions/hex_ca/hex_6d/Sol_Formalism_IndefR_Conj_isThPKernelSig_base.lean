-- Prove2me | solution 1 for Formalism.IndefR.Conj.isThPKernelSig_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:34.022713+00:00
-- url     : https://prove2.me/submissions/d2837455-28b2-4d3e-b318-f9ff3b37ae79

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Theorems.hex_d2.hex_dc.Thm_Formalism_IndefR_Conj_isConjChar_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Conj
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ)
    (μL : ℕ → (AE D)ˣ →* D.what₂.LLˣ) (ηL : (AE D)ˣ →* D.what₂.LLˣ) (μ : ℕ → (AE D)ˣ →* Circle)
    (η : (AE D)ˣ →* Circle) (hμ : ∀ k, IsHeckeChar D (μ k)) (hη : IsHeckeChar D η) (j : ℕ) (Vj Wj : HSp D)
    (th : GA D Wj → GA D Vj → (Datum.WO Vj Wj → ℂ) → ℂ) (h : Lift.IsThPKernel ψ μ η j Vj Wj th) :
    IsThPKernelSig ψ D.what₂.embLL μL ηL μ η j Vj Wj th :=
  ⟨μ, η, fun k => isConjChar_base (hμ k), isConjChar_base hη, h⟩
end Formalism.IndefR.Conj
