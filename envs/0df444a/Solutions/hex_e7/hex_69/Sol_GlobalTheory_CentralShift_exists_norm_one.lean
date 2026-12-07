-- Prove2me | solution 1 for GlobalTheory.CentralShift.exists_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:52.441709+00:00
-- url     : https://prove2.me/submissions/f28162d6-8d94-42c6-928b-a57767cfd182

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_7c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveOfIndep
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
import Theorems.hex_3b.hex_94.Thm_GlobalTheory_CentralShift_exists_int_res
import Theorems.hex_4e.hex_e4.Thm_GlobalTheory_CentralShift_res_of_mul_eq
import Theorems.hex_55.hex_5b.Thm_GlobalTheory_CentralShift_idemSum_div_int
import Theorems.hex_64.hex_80.Thm_GlobalTheory_CentralShift_unit_aux
import Theorems.hex_5f.hex_8c.Thm_GlobalTheory_CentralShift_finSw_cA_int
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_TameProd_resS_idemSum
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CentralShift
open GlobalTheory.LevSplit
variable {D : D7}
namespace GlobalTheory.CentralShift
theorem _root_.solution {e : Formalism.L2.Theta.AE D} {S : Finset (Pl D.host.E)} (he : IsIdemSum e S)
    (c : ∀ P : S, (kP P.1)ˣ) : ∃ u : Formalism.L2.Theta.AE D, u * cA D u = 1 ∧ (e + cA D e) * (u - 1) = u - 1 ∧
      ∃ hu : finSw D u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E,
        ∀ P : S, resS D.host.F P.1 ⟨finSw D u, hu⟩ = (c P : kP P.1) := by
  obtain ⟨a, h0, ha⟩ := exists_int_res S c
  have hn : ∀ P ∈ S, a ∉ P.asIdeal := fun P hP h => by
    have := P.isPrime
    exact (c ⟨P, hP⟩).ne_zero ((ha ⟨P, hP⟩).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
  have h0' : (a : D.host.E) ≠ 0 := fun h => h0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  obtain ⟨i1, r1⟩ := GlobalTheory.TameProd.resS_idemSum he
  have i1' : finSw D e ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := i1
  have i2 : finSw D (incA D (a : D.host.E)) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := (oToS D.host.F D.host.E a).2
  have hai : incA D (a : D.host.E) * incA D ((a : D.host.E)⁻¹) = 1 := by
    rw [← RingHom.map_mul, mul_inv_cancel₀ h0', RingHom.map_one]
  obtain ⟨u, u1, u2, u3, u4⟩ := unit_aux (cA D) Formalism.L2.Theta.cA_cA (finSw D) _ finSw_cA_int
    (GlobalTheory.PlaceDatum.idemSum_mul_self he) he.2 hai i1' i2 (idemSum_div_int he h0 hn)
  refine ⟨u, u1, u3, u2, fun P => ?_⟩
  have e1 : (⟨finSw D e, i1'⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) * ⟨finSw D u, u2⟩ =
      ⟨finSw D e, i1'⟩ * oToS D.host.F D.host.E a :=
    Subtype.ext (((finSw D).map_mul _ _).symm.trans ((congrArg (finSw D) u4).trans ((finSw D).map_mul _ _)))
  exact (res_of_mul_eq P.1 (r1 P.1 P.2) e1).trans ((resS_oToS P.1 a).trans (ha P))
end GlobalTheory.CentralShift
