-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocFacts.lf_dual_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:41:28.760746+00:00
-- url     : https://prove2.me/submissions/cbff3063-7a67-4c21-8c48-08f42bea330b

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_e0.hex_5b.Thm_Formalism_L2_SG_Pf_LocFacts_lf_psiE_one
import Theorems.hex_dc.hex_e2.Thm_Formalism_L2_SG_Pf_LocFacts_lf_int_of_alg
import Theorems.hex_b8.hex_58.Thm_Formalism_L2_SG_Pf_LocFacts_lf_tr_mem
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Pf_LocFacts_lf_trQ_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
open PI.CntNotIntW
variable {D : D7}
attribute [local instance] LocCP.factRes
variable (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution (Z : LocDat D) (z : (D.s.atP p).Fp)
    (hz : ∀ c ∈ 𝒪[(D.s.atP p).Fp], ‖Algebra.trace ℚ_[Loc.resChar p] (D.s.atP p).Fp (c * z)‖ ≤ 1) :
    z * Z.δ p ∈ 𝒪[(D.s.atP p).Fp] := by
  obtain ⟨-, hδ, -, hO, hpsi, -⟩ := Z.agree p
  apply lf_int_of_alg
  rw [← hO]
  apply ((Z.M p).L.additive_character_dual_ring _).1
  intro y hy
  rw [hpsi]
  have e : -(algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (z * Z.δ p) * y *
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep z * (-y) := by
    have h1 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) *
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hδ, map_one]
    rw [map_mul]
    linear_combination (-(algebraMap (D.s.atP p).Fp (D.s.atP p).Ep z * y)) * h1
  rw [e]
  apply lf_psiE_one
  rw [lf_trQ_mul, mul_comm]
  rw [hO] at hy
  exact hz _ (lf_tr_mem p _ (neg_mem hy))
end Formalism.L2.SG.Pf.LocFacts
