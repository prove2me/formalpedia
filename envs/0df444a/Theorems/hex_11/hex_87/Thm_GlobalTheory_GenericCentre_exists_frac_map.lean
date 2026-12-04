-- Prove2me | Theorems.hex_11.hex_87.Thm_GlobalTheory_GenericCentre_exists_frac_map
-- name    : GlobalTheory.GenericCentre.exists_frac_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:00:59.63209+00:00
-- url     : https://prove2.me/theorems/1187b4ed-0254-5d22-a39d-5364f25488d3
-- title:
--   Generic Centre: exists frac map
-- statement:
--   The Generic Centre construction uses the exists frac map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueFactor.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueFactor.lean#L68-L73

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_f6.hex_ae.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtPtUnique
import Definitions.hex_0b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLiftingStatement
import Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrResidueTranscendenceStatement
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsEigenBasis
import Definitions.hex_6c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFrameExtensionExists
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvrStatement
import Definitions.hex_a4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFactor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.GenericCentre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}

theorem GlobalTheory.GenericCentre.exists_frac_map {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (φ : A →+* B)
    (h : Function.Injective φ) : ∃ φF : FractionRing A →+* FractionRing B,
      φF.comp (algebraMap A (FractionRing A)) = (algebraMap B (FractionRing B)).comp φ := by sorry
