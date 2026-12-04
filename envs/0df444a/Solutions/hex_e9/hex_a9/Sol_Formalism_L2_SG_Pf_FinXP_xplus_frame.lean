-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.xplus_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:38.461708+00:00
-- url     : https://prove2.me/submissions/f6733654-f08a-409b-85ea-18893bcf37b9

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_28.hex_cc.Thm_Formalism_L2_SG_Pf_FinXP_map_X_of_e
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_SG_Pf_frame_castSucc_sat
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {G K : LFlag S r T'} {φ : S.V ≃ₗ[E] S.V} (hf : ∀ a, frame K a = φ (frame G a))
    {w : S.V} (hw : w ∈ Xplus G) : φ w ∈ Xplus K := by
  unfold Xplus FlagG.Xplus at hw ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have he : ∀ a, φ (G.fl.e a) = K.fl.e a := fun a => by
    have := hf (Fin.castSucc a)
    rw [frame_castSucc_sat, frame_castSucc_sat] at this; exact this.symm
  have hz : φ G.fl.z = K.fl.z := by
    have := hf (Fin.last _)
    rw [frame_last_sat, frame_last_sat] at this; exact this.symm
  have hxK : φ x ∈ K.fl.X := map_X_of_e he hx
  rw [map_add, map_smul, hz]
  exact add_mem (Submodule.mem_sup_left hxK) (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨c, rfl⟩))
end Formalism.L2.SG.Pf.FinXP
