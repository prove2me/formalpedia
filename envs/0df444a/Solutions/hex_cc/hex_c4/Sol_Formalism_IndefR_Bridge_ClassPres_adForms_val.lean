-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.adForms_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:05:48.873763+00:00
-- url     : https://prove2.me/submissions/5322821b-d718-48c4-b965-b1865834f053

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
noncomputable section
namespace Formalism.IndefR.Bridge
open Formalism.L2.DIV
section Avg
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Avg
namespace ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
private theorem eq_decG_mul_y_decC_mul_decK (h : G) : h = ι (P.decG h) * P.y (P.decC h) * (P.decK h : G) :=
  (P.reps h).exists.choose_spec.choose_spec.choose_spec
end ClassPres
end Formalism.IndefR.Bridge
noncomputable section
namespace Formalism.IndefR.Bridge
section
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
end
end Formalism.IndefR.Bridge
noncomputable section
namespace Formalism.IndefR.Bridge
section IPV
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}
end IPV
end Formalism.IndefR.Bridge
end
end
end
end

set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
namespace Formalism.IndefR.Bridge.ClassPres
theorem _root_.solution {F : G → W} (hF : F ∈ AdForms ι ρ J χ) (h : G) :
    F h = (χ (P.decK h) : ℂ) • ρ (P.decG h) (F (P.y (P.decC h))) := by
  have hm : ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h) := hF
  conv_lhs => rw [eq_decG_mul_y_decC_mul_decK P h]
  exact hm _ _ _
end Formalism.IndefR.Bridge.ClassPres
