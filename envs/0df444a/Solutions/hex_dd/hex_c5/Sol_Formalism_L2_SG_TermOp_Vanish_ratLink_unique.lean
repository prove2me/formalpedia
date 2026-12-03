-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.ratLink_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:14.183529+00:00
-- url     : https://prove2.me/submissions/4c0c461f-0216-4b28-aa6c-b93f6b203a4a

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_0d.hex_1f.Thm_Formalism_L2_SG_TermOp_Vanish_crd_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution {x y : X.B.I.GA} {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x n)
    (hy : RatLink X y n) : x = y := by
  obtain ⟨M, -, h1, h2, h3⟩ := hx
  obtain ⟨M', -, g1, g2, g3⟩ := hy
  have hMM : (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) = M' := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun w => ?_
    obtain ⟨z, rfl⟩ := crd_surj X w
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← h3, ← g3]
  refine Prod.ext (funext fun v => ?_) ?_
  · apply Subtype.ext
    apply Units.ext
    show uMat (x.1 v) = uMat (y.1 v)
    rw [h1, g1, hMM]
  · apply Subtype.ext
    apply Units.ext
    show X.B.I.fmat x.2 = X.B.I.fmat y.2
    rw [h2, g2, hMM]
end Formalism.L2.SG.TermOp.Vanish
