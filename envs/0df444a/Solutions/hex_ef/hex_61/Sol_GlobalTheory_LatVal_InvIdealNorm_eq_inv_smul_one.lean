-- Prove2me | solution 1 for GlobalTheory.LatVal.InvIdealNorm.eq_inv_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:12:32.442026+00:00
-- url     : https://prove2.me/submissions/80acf2fe-f1b7-4646-a6b3-cc1176e5f0ea

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_c2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmCurveTorsionTransportSecondPeriod
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModule
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_73.hex_1e.Thm_GlobalTheory_LatVal_CurveTransport_isInvIdealOf_inv_smul_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LatVal GlobalTheory.LatVal.InvIdealNorm
open scoped GlobalTheory.Idele
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.LatVal.InvIdealNorm
theorem _root_.solution {t : (Af K)ˣ} {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h : IsInvIdealOf t 𝔞) :
    𝔞 = t⁻¹ • (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  have h' := GlobalTheory.LatVal.CurveTransport.isInvIdealOf_inv_smul_one t
  ext x
  rw [h x, h' x]
end GlobalTheory.LatVal.InvIdealNorm
