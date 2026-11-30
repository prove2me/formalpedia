-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.sobRepM_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:47.793913+00:00
-- url     : https://prove2.me/submissions/037d053a-d06b-47ee-9def-03b72cfa5546

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Theorems.hex_95.hex_71.Thm_Formalism_IndefR_Tow_OrbStPf_conj_mem
import Theorems.hex_0f.hex_54.Thm_Formalism_IndefR_Tow_OrbStPf_rep_mul
import Theorems.hex_60.hex_b4.Thm_Formalism_IndefR_Tow_OrbStPf_rep_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (D : D7) : SobRepM D := by
  intro S Ss M τ
  have hds := M.ds τ
  have hfr := M.fr_unit τ
  have hconj : ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D S τ),
      M.fr τ * g * (M.fr τ)⁻¹ ∈ Formalism.MainNotions.S.UJset (M.ε τ) := fun g hg =>
    OrbStPf.conj_mem _ _ _ _ hfr (M.fr_gram τ) hg
  refine ⟨hds.1, OrbStPf.rep_one M τ, fun a ha b hb => OrbStPf.rep_mul M τ a b ha hb,
    fun g hg v => hds.2.2.1.2.1 _ (hconj g hg) v, fun v => ?_⟩
  have hc : Continuous fun g : Matrix (Fin S.rank) (Fin S.rank) ℂ => M.fr τ * g * (M.fr τ)⁻¹ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (hds.2.2.1.2.2 v).comp hc.continuousOn (fun g hg => hconj g hg)
end Formalism.IndefR.Tow.SobPf
