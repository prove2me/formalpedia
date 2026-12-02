-- Prove2me | solution 1 for GlobalTheory.Ker.Inhab.exists_ctx_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:28:01.423689+00:00
-- url     : https://prove2.me/submissions/be5fda31-3a81-4979-9239-8fa0a6584651

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticBasisOfSelfD
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Theorems.hex_8e.hex_f1.Thm_GlobalTheory_Ker_Inhab_exists_ctx
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_Ker_Inhab_isSelfDualC_std
import Theorems.hex_97.hex_e9.Thm_GlobalTheory_Ker_Inhab_sigOK_std
import Theorems.hex_40.hex_20.Thm_GlobalTheory_Ker_Inhab_gram_pos
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable {D : D7}
namespace GlobalTheory.Ker.Inhab
theorem _root_.solution (D : D7) (n p q : ℕ) : ∃ (S T : HSp D) (C : Ctx S T), S.rank = 2 * n ∧ C.X.p0 = p ∧
    C.q0 = q ∧ S.SigOK ∧ T.SigOK ∧ ∃ B : C.Bas, C.IsB B := by
  obtain ⟨C, h1, h2, -, h3⟩ := exists_ctx D (Examples₂.posSpace Examples₂.star_isIntegral (2 * n))
    (Examples₂.stdSpace Examples₂.star_isIntegral (p + q) (fun i => decide (p ≤ (i : ℕ))) p q) p q (Examples₂.stdLat (p + q))
    (gram_pos D _) (even_two_mul n) rfl (sigOK_std D p q) (fun _ => rfl) (isSelfDualC_std D _ _ p q)
  exact ⟨_, _, C, rfl, h1, h2, Examples₂.posSpace_sigOK _ _, sigOK_std D p q, h3⟩
end GlobalTheory.Ker.Inhab
