-- Prove2me | solution 1 for GlobalTheory.FrobOrder.sigma_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:08.513613+00:00
-- url     : https://prove2.me/submissions/850c5d26-dc1b-4eff-a0d4-27d9765e94d1

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_ae.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusOrderOnMaxUnramified
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_19.hex_0b.Thm_GlobalTheory_Pst_eq_of_pow_eq_one_of_norm_sub_lt
import Theorems.hex_03.hex_69.Thm_GlobalTheory_Pst_norm_eq_one_of_pow_eq_one
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.BKReal GlobalTheory.AinfK
open GlobalTheory GlobalTheory.FrobOrder
namespace GlobalTheory.FrobOrder
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (x : ↥(K0 K)) {m : ℕ} (h0 : 0 < m)
    (hm : ¬ l ∣ m) (hx : x ^ m = 1) : (P.PD K).σ x = x ^ l := by
  have hc : (x : Om l) ^ m = 1 := congrArg Subtype.val hx
  have h1 : (P.PD K).σ x ^ m = 1 := by rw [← map_pow, hx, map_one]
  have h2 : (((P.PD K).σ x : ↥(K0 K)) : Om l) ^ m = 1 := congrArg Subtype.val h1
  have h3 : ((x : Om l) ^ l) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
  have h4 : ‖(x : Om l)‖ = 1 := GlobalTheory.Pst.norm_eq_one_of_pow_eq_one h0 hc
  have h5 := P.PD_σ K x h4.le
  have h6 := GlobalTheory.Pst.eq_of_pow_eq_one_of_norm_sub_lt hm h2 h3 h5
  exact Subtype.ext h6
end GlobalTheory.FrobOrder
