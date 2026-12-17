-- Prove2me | Theorems.hex_10.hex_3d.Thm_GlobalTheory_MBLow_ArchProof_exists_cd
-- name    : GlobalTheory.MBLow.ArchProof.exists_cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:02:21.214847+00:00
-- url     : https://prove2.me/theorems/103d1c1c-7ad6-579a-8c18-b218d7abd37a
-- title:
--   Arch Proof: exists cd
-- statement:
--   The Arch Proof construction uses the exists cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyRuleComplexExistenceJetsKeyValue.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyRuleComplexExistenceJetsKeyValue.lean#L61-L71

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionZeroCase
import Definitions.hex_10.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaDescriptionAbelianPartStatement
import Definitions.hex_b9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealCoords
import Definitions.hex_57.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqDetBlock
import Definitions.hex_1f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValRPush
import Definitions.hex_90.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvTEqTerm
import Definitions.hex_20.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyDeriv
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralLabels
import Definitions.hex_7a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOfLabels
import Definitions.hex_79.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefFromBlocks
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuad
import Definitions.hex_35.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableGen
import Definitions.hex_a6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermsumTrFacDifferentiable
import Definitions.hex_0b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThJetOfNormalForm
import Definitions.hex_20.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullMulVec
import Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValueClassicalNormalForm
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyInNf
import Definitions.hex_86.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyRuleComplexExistenceJetsKeyValue
import Theorems.hex_ef.hex_4b.Thm_GlobalTheory_MBLow_Cl_PsiFrame_exists_cd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.ArchProof

theorem GlobalTheory.MBLow.ArchProof.exists_cd (κ : Rule) (hκ : Rule4 κ) {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    {D : DegPre R} (h1 : D.PsiEven) (h2 : D.TauBimult) [Algebra (FractionRing R) ℂ] {N : NumD ℂ} (ν : NumOf D ℂ N)
    {r : ℕ} (bX : Module.Basis (Fin r) ℤ N.X) :
    ∃ (d : CD N D.P.g r bX) (_ : Geo ν d.toAB), KeyOK κ ν d.toAB := by sorry
