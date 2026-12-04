-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.q_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:12:51.396652+00:00
-- url     : https://prove2.me/submissions/24b4412c-2027-427b-b5ca-676a4ade6b77

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (δ : V ≃ₗ[E] V) (W : Submodule E V) (hW : W.map (δ : V →ₗ[E] V) = W)
    (hX : (⊥ : Submodule E V).map (δ : V →ₗ[E] V) = ⊥) (hone : qEquiv δ W ⊥ hW hX = 1) : ∀ w ∈ W, δ w = w := by
  intro w hw
  have h1 := DFunLike.congr_fun hone (Submodule.Quotient.mk (⟨w, hw⟩ : W))
  unfold qEquiv Xc at h1
  change Submodule.Quotient.mk (δ.ofSubmodules W W hW ⟨w, hw⟩) = Submodule.Quotient.mk (⟨w, hw⟩ : W) at h1
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.mem_bot] at h1
  have h2 : δ w - w = 0 := h1
  exact sub_eq_zero.mp h2
end Formalism.L2.SG.PoincareInHH.Cut.GU
