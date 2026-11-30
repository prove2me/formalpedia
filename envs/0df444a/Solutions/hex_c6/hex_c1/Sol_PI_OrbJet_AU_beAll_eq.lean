-- Prove2me | solution 1 for PI.OrbJet.AU.beAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:18:38.786056+00:00
-- url     : https://prove2.me/submissions/371cdc7e-48d5-4d01-bb1f-3c6517fa28b7

import Definitions.hex_5e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_JetTdegEqDegree
import Definitions.hex_7a.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetDegreeBound_ProdMonomialOne
import Theorems.hex_2f.hex_5a.Thm_PI_OrbJet_AU_hasSubst_Xs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.OrbJet PI.OrbJet.AU
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbJet.OrbW PI.OrbShared
variable (D : D7) (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AU
theorem _root_.solution {N0 N1 : ℕ} (R : Finset (Pl D)) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) :
    beAll D p (N0 := N0) (N1 := N1) R sg be =
      ∑ r ∈ R, rename (pE D p r (Fin N0 × Fin N1)) (sg r • bsum D p (be r)) := by
  unfold beAll bsum
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_Xs D p a b) (MvPowerSeries.HasSubst.X_comp _)]
  congr 1
  funext s
  rw [MvPowerSeries.subst_X (MvPowerSeries.HasSubst.X_comp _)]
  rfl
end PI.OrbJet.AU
