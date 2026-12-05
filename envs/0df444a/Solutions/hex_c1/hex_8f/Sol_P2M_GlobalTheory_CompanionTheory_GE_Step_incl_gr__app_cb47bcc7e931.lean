-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GE_Step_incl_gr__app_cb47bcc7e931
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:17.012694+00:00
-- url     : https://prove2.me/submissions/3880625e-c4d2-4d42-bd0c-9cac0ef9c78a

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_f9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGenerators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
namespace GlobalTheory.CompanionTheory.GE.Step
variable {X : Scheme.{0}} {P : X.Modules}
private theorem portHelperfbe376733043 {S : ℕ → Subobject P} (hS : ∀ e, S (e + 1) ≤ S e) (e : ℕ) :
    incl hS e ≫ grπ hS e = 0 := cokernel.condition _
end GlobalTheory.CompanionTheory.GE.Step
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step

theorem solution {X : Scheme.{0}} {P : X.Modules} {S : ℕ → Subobject P}
    (hS : ∀ e, S (e + 1) ≤ S e) (e : ℕ) (V : X.Opens) (y : Γ((lvl S (e + 1) : X.Modules), V)) :
    (grπ hS e).app V ((incl hS e).app V y) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, GlobalTheory.CompanionTheory.GE.Step.portHelperfbe376733043]
  rfl
