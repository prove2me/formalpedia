-- Prove2me | Theorems.hex_18.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_valAt__appLE_2c87a37a52b8
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_valAt__appLE_2c87a37a52b8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:15.678987+00:00
-- url     : https://prove2.me/theorems/18fbe6dd-c50c-4d39-8f38-c91ce6213edf
-- title:
--   P2 M Global Theory Companion Theory Ar Sl Key Deg Arch val At  app LE 2c87a37a52b8: P2 M Global Theory Companion Theory Ar Sl Key Deg Arch val At  app LE 2c87a37a52b8
-- statement:
--   The P2 M Global Theory Companion Theory Ar Sl Key Deg Arch val At  app LE 2c87a37a52b8 construction uses the P2 M Global Theory Companion Theory Ar Sl Key Deg Arch val At  app LE 2c87a37a52b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KeyDegreePpData.lean#L138-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KeyDegreePpData.lean#L138-L144

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_d2.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KeyDegreePpData
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyDegArch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_valAt__appLE_2c87a37a52b8 {X Y : Scheme.{0}} (r : Sp ℂ ⟶ Y) (F : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (e : V ≤ F ⁻¹ᵁ U)
    (hr : ⊤ ≤ r ⁻¹ᵁ V) (f : Γ(X, U)) : valAt' r V ((F.appLE U V e).hom f) = valAt' (r ≫ F) U f := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Sl».«KeyDegArch».«valAt'_appLE» := P2M_GlobalTheory_CompanionTheory_Ar_Sl_KeyDegArch_valAt__appLE_2c87a37a52b8
