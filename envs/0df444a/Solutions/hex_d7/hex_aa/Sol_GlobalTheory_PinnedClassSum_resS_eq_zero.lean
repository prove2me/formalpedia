-- Prove2me | solution 1 for GlobalTheory.PinnedClassSum.resS_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:54:33.157533+00:00
-- url     : https://prove2.me/submissions/a90dd2ae-b161-4a8a-a6bd-66700723772d

import Mathlib
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DatEqOfPhiHat
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_3f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastPosWtAOfPins
import Definitions.hex_59.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapTopLastPosRun
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_d7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfForallAlgHom
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
import Definitions.hex_00.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmulEntry
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitCOfCXiAt
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Theorems.hex_3a.hex_08.Thm_GlobalTheory_PinnedClassSum_exists_of_mem_closure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinnedClassSum
open GlobalTheory.GeoLevel GlobalTheory.Member Formalism.L2.Host
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000
namespace GlobalTheory.PinnedClassSum
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} {P : Pl D.host.E} (hP : I ≤ P.asIdeal)
    {z : Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ GlobalTheory.AdLat.hat1 D.host.F (algebraMap (𝓞 D.host.E) D.host.E '' (I : Set (𝓞 D.host.E)))) :
    ∃ Z : Formalism.L2.Herm.intAf D.host.F D.host.E, unswap D Z = z ∧ resS D.host.F P Z = 0 := by
  refine exists_of_mem_closure _ (unswap D) (resS D.host.F P) _ ?_ hz
  rintro _ ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
  have hm : (1 : D.host.E) ⊗ₜ[D.host.F] a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)
  refine ⟨oToS _ _ x * ⟨_, hm⟩, ?_, ?_⟩
  · rw [Subring.coe_mul, map_mul]
    change ((1 : Af D.host.F) ⊗ₜ[D.host.F] (x : D.host.E)) * (a ⊗ₜ[D.host.F] (1 : D.host.E)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · rw [RingHom.map_mul, resS_oToS, Ideal.Quotient.eq_zero_iff_mem.2 (hP hx), zero_mul]
end GlobalTheory.PinnedClassSum
