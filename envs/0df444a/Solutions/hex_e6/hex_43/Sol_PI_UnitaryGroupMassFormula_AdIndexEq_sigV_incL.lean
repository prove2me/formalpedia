-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.sigV_incL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:37:21.276199+00:00
-- url     : https://prove2.me/submissions/18fc3f86-e1e6-4136-bf42-131bbfe74a89

import Definitions.hex_32.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertPowDefs
import Definitions.hex_55.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertQRG
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_44.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Hensel
import Definitions.hex_bf.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_InertPowD
import Theorems.hex_6e.hex_d9.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_incL_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F)) (p : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv I.F v) :
    sigV I v (incL I v p) = incL I v p := by
  rw [incL_apply]
  simp [sigV]
end PI.UnitaryGroupMassFormula.AdIndexEq
