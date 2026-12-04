-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.reduction_eq_zero_of_integral_div_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:55:04.109682+00:00
-- url     : https://prove2.me/submissions/33fdbbfa-7286-49ae-b031-b26830620c94

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
variable {E K : Type} [Field E] [NumberField E] [Field K]
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : IntAt P (a / (qOf P : E))) : redP P a = 0 := by
  have hq := GlobalTheory.Proof.NormalFormAtPrime.qOf_ne_zero P
  have e : (qOf P : E) = algebraMap (𝓞 E) E (qOf P : 𝓞 E) := by rw [map_natCast]
  have h1 : redP P (qOf P : E) = 0 := by
    rw [e, reduction_coe, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.absNorm_mem _
  have h2 : a = (qOf P : E) * (a / (qOf P : E)) := by field_simp
  rw [h2, reduction_mul (e ▸ IntAt.coe P _) h, h1, zero_mul]
end GlobalTheory.Mem.Col2
