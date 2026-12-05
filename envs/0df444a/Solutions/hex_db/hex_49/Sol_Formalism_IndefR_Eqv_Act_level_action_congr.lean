-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.level_action_congr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:44.089103+00:00
-- url     : https://prove2.me/submissions/7e0bf74e-728f-46c6-a6c3-040b3c7be137

import Definitions.hex_14.hex_73.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PrincipalLevelAction
import Definitions.hex_8d.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqAct
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Theorems.hex_61.hex_9c.Thm_P2M_Formalism_IndefR_Eqv_Act_choose_congr__aa0e8e259838
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
theorem solution {L1 L2 : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} (g1 : Formalism.L2.DIV.G0 L1.Pg L1.r)
    (g2 : Formalism.L2.DIV.G0 L2.Pg L2.r) (hI : ∀ κ, IsLevelLift V β L1 g1 κ ↔ IsLevelLift V β L2 g2 κ)
    (hc : ∀ κ, levChi V β (flagL L1) κ = levChi V β (flagL L2) κ) :
    actG0 V β L1 g1 = actG0 V β L2 g2 := by
  funext F
  unfold actG0
  by_cases h : ∃ κ, IsLevelLift V β L1 g1 κ
  · have h' : ∃ κ, IsLevelLift V β L2 g2 κ := let ⟨κ, hκ⟩ := h; ⟨κ, (hI κ).1 hκ⟩
    rw [dif_pos h, dif_pos h', choose_congr' h h' (funext fun κ => propext (hI κ))]
    simp only [hc]
  · have h' : ¬ ∃ κ, IsLevelLift V β L2 g2 κ := fun ⟨κ, hκ⟩ => h ⟨κ, (hI κ).2 hκ⟩
    rw [dif_neg h, dif_neg h']
