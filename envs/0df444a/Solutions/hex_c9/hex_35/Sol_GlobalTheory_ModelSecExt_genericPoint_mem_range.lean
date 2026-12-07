-- Prove2me | solution 1 for GlobalTheory.ModelSecExt.genericPoint_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:41:19.509522+00:00
-- url     : https://prove2.me/submissions/0176e61b-dee8-405b-9939-98a505891778

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroLocusSectionPullbackExtends
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_HtSelfInter_charZero_residueField_genericPoint
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModelSecExt
open GlobalTheory.PrimSec GlobalTheory.AbLaw
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.ModelSecExt
theorem _root_.solution (M : TrueGeo.Model Y) :
    haveI := M.ar.isIntegral; genericPoint M.X ∈ Set.range M.j := by
  haveI := M.ar.isIntegral
  have := M.ar.finite
  have := M.ar.isDomain
  haveI := HtSelfInter.charZero_residueField_genericPoint M.ar.charZero
  have h0 := Mean4O.asIdeal_eq_bot M.p (genericPoint M.X)
  have hr : genericPoint M.X ∈ Set.range (Limits.pullback.fst M.p (spMap (algebraMap (𝓞 F) F))) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨IsLocalRing.closedPoint F, PrimeSpectrum.ext ?_⟩
    show Ideal.comap (algebraMap (𝓞 F) F) (IsLocalRing.maximalIdeal F) = _
    rw [IsLocalRing.maximalIdeal_eq_bot, h0]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective _ _)
  obtain ⟨z, hz⟩ := hr
  refine ⟨M.pb.isoPullback.inv z, ?_⟩
  rw [← hz, ← M.pb.isoPullback_inv_fst, Scheme.Hom.comp_apply]
end GlobalTheory.ModelSecExt
