-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.mem_unQ_iff_ord_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:33.809473+00:00
-- url     : https://prove2.me/submissions/ddfc3ec6-b19c-4cba-a336-42676c3db486

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero
import Theorems.hex_43.hex_46.Thm_GroundTheory_LocalField_ord_units_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta
namespace GlobalTheory.CompanionTheory.FexTheta
theorem _root_.solution {v : Pl} (w : (Qv v)ˣ) :
    w ∈ unQ v ↔ ord ((w : (Qv v)ˣ) : Qv v) = 0 := by
  have key : ∀ x : (Qv v)ˣ, ((x : Qv v) ∈ 𝒪[Qv v]) ↔ 0 ≤ ord (x : Qv v) := by
    intro x
    have h : ((x : Qv v) ∈ (𝒪[Qv v] : Set (Qv v))) ↔
        (x : Qv v) ∈ (valBall (Qv v) 0 : Set (Qv v)) := by rw [coe_valBall_zero]
    exact h.trans (mem_valBall_iff_le_ord x.ne_zero)
  show ((w : Qv v) ∈ 𝒪[Qv v] ∧ ((w⁻¹ : (Qv v)ˣ) : Qv v) ∈ 𝒪[Qv v]) ↔ _
  rw [key, key, ord_units_inv]
  omega
end GlobalTheory.CompanionTheory.FexTheta
