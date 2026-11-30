-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_subst_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:44.200576+00:00
-- url     : https://prove2.me/submissions/000b3631-6dbc-4d53-90a6-4d790350a2ad

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Theorems.hex_52.hex_17.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_lX_const
import Theorems.hex_4b.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_tOf_const
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_33.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_log_at
import Theorems.hex_2e.hex_a6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_logF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (K' : Type) [Field K'] [Algebra (K0 p) K'] {σ τ : Type} [Finite σ] (vp : K')
    (μ : PowerSeries K') (h0 : PowerSeries.constantCoeff μ = 0)
    (h1 : (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X)
    (L : σ → MvPowerSeries τ K') (hL0 : ∀ i, MvPowerSeries.constantCoeff (L i) = 0) (U : MvPowerSeries σ K') :
    MvPowerSeries.subst (fun i => MvPowerSeries.C vp * L i) U =
      MvPowerSeries.subst (tOf vp μ L) (inParamK p K' U) := by
  have hsh : MvPowerSeries.HasSubst (tOf vp μ L) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (th_tOf_const vp μ h0 L hL0)
  unfold inParamK
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero (th_lX_const p K')) hsh]
  congr 1
  funext i
  have hX : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries σ K') :=
    PowerSeries.HasSubst.of_constantCoeff_zero (MvPowerSeries.constantCoeff_X i)
  have e3 : MvPowerSeries.subst (tOf vp μ L) (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ K')
      (PowerSeries.map (algebraMap (K0 p) K') (logF p))) =
      PowerSeries.subst (MvPowerSeries.subst (tOf vp μ L) (MvPowerSeries.X i : MvPowerSeries σ K'))
        (PowerSeries.map (algebraMap (K0 p) K') (logF p)) :=
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.hasSubst_iff.1 hX) hsh _
  rw [e3, MvPowerSeries.subst_X hsh, map_logF]
  exact (log_at p K' vp μ h0 h1 (L i) (hL0 i)).symm
end Formalism.MainNotions.FormalGroupSystem.Pf
