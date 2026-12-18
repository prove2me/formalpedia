-- Prove2me | Theorems.hex_1f.hex_49.Thm_GlobalTheory_HTGlueIsoPol_glue_pairing_eq_zero
-- name    : GlobalTheory.HTGlueIsoPol.glue_pairing_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:22:22.788332+00:00
-- url     : https://prove2.me/theorems/1f4993b3-a636-5219-84ae-77f09395bc3a
-- title:
--   HTGlue Iso Pol: glue pairing eq zero
-- statement:
--   The HTGlue Iso Pol construction uses the glue pairing eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphFiltrationIsotropicPolaris.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphFiltrationIsotropicPolaris.lean#L70-L85

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_31.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilLagrangianOfLocal
import Definitions.hex_6f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeLiftAlongNilpotent
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_52.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystalOfDualAbelianScheme
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualAbelianSchemeExistsBiduality
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_27.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationIsotropicPolaris
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_98.hex_6c.Thm_GlobalTheory_AbCoh_SplitCx_bc
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_b2.hex_86.Thm_GlobalTheory_TanForms_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTGlueIsoPol
open GlobalTheory.AbDual

theorem GlobalTheory.HTGlueIsoPol.glue_pairing_eq_zero {k : Type} [Field k] {d : ℕ} {H M : Type*} [AddCommGroup H] [Module k H]
    [AddCommGroup M] [Module (TrivSqZeroExt k (Fin d → k)) M]
    (bc : H →ₛₗ[algebraMap k (TrivSqZeroExt k (Fin d → k))] M)
    (Φ : M →ₗ[TrivSqZeroExt k (Fin d → k)] M →ₗ[TrivSqZeroExt k (Fin d → k)] TrivSqZeroExt k (Fin d → k))
    (φ : LinearMap.BilinForm k H) (key : ∀ u v, Φ (bc u) (bc v) = algebraMap k _ (φ u v))
    {x y : H} {u v : Fin d → H} (hxy : φ x y = 0) (huv : ∀ j, φ (u j) y + φ x (v j) = 0) :
    Φ (bc x + ∑ j, (TrivSqZeroExt.inr (Pi.single j 1) : TrivSqZeroExt k (Fin d → k)) • bc (u j))
      (bc y + ∑ j, (TrivSqZeroExt.inr (Pi.single j 1) : TrivSqZeroExt k (Fin d → k)) • bc (v j)) = 0 := by sorry
