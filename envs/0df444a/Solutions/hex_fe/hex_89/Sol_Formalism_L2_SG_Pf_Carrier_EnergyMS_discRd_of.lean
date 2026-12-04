-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyMS.discRd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:35:20.634547+00:00
-- url     : https://prove2.me/submissions/f80ea33e-271d-430d-b80d-5fac4eefc458

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.EnergyMS
theorem _root_.solution (hE : DiscEF) (hd : DegE) : DiscRd := by
  intro D X
  have hdisc : NumberField.discr X.B.I.E = NumberField.discr D.host.E :=
    NumberField.discr_eq_discr_of_algEquiv (K := X.B.I.E) X.ιE.toRatAlgEquiv
  have h1 := hE D X
  rw [hdisc] at h1
  have h2 := hd D
  have ha : 0 ≤ |((NumberField.discr X.B.I.F : ℤ) : ℝ)| := abs_nonneg _
  have hpos : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
  have hf : (D.R.f : ℝ) ≠ 0 := by
    have : D.R.f ≠ 0 := by omega
    exact_mod_cast this
  unfold Formalism.BasicNotions.Host.rdE
  rw [h1, h2, ← Real.rpow_natCast (|((NumberField.discr X.B.I.F : ℤ) : ℝ)|) 2, ← Real.rpow_mul ha,
    ← Real.rpow_natCast _ D.R.f, ← Real.rpow_mul ha]
  have hex : ((2 : ℕ) : ℝ) * (1 / ((2 * D.R.f : ℕ) : ℝ)) * (D.R.f : ℝ) = 1 := by
    push_cast
    field_simp
  rw [hex, Real.rpow_one]
end Formalism.L2.SG.Pf.Carrier.EnergyMS
