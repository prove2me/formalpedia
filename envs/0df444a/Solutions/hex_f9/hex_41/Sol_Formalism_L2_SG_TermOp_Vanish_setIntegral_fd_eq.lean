-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.setIntegral_fd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:16.683276+00:00
-- url     : https://prove2.me/submissions/369c9414-a00a-4335-95db-21335841b85a

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_78.hex_15.Thm_Formalism_L2_SG_TermOp_Vanish_isFD_of_SF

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
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    {Ω Ω' : Set G} (hΩ : IsSF (Γ : Set G) Ω) (hΩ' : IsSF (Γ : Set G) Ω') (f : G → V)
    (hf : ∀ s ∈ Γ, ∀ x, f (s * x) = f x) : ∫ x in Ω, f x ∂μ = ∫ x in Ω', f x ∂μ := by
  exact (isFD_of_SF Γ hΩ μ).setIntegral_eq (isFD_of_SF Γ hΩ' μ) (fun g x => hf g g.2 x)
end Formalism.L2.SG.TermOp.Vanish
