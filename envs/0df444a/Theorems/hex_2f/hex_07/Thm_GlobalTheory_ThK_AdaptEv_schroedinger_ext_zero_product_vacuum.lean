-- Prove2me | Theorems.hex_2f.hex_07.Thm_GlobalTheory_ThK_AdaptEv_schroedinger_ext_zero_product_vacuum
-- name    : GlobalTheory.ThK.AdaptEv.schroedinger_ext_zero_product_vacuum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:12:18.064413+00:00
-- url     : https://prove2.me/theorems/2f079b6e-de15-5bc0-82a7-2bb012c4ac66
-- title:
--   Adapt Ev: schroedinger ext zero product vacuum
-- statement:
--   The Adapt Ev construction uses the schroedinger ext zero product vacuum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DotProductSplitBlocks.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DotProductSplitBlocks.lean#L26-L46

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosHomApply
import Definitions.hex_00.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductSplitBlocks
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem GlobalTheory.ThK.AdaptEv.schroedinger_ext_zero_product_vacuum {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ ι κ₁ : Type} [Fintype κ] [Fintype ι] [Fintype κ₁]
    (eq : κ ≃ ι ⊕ κ₁) (α β : κ → R) (a b : κ₁ → R) (A : (ι → R) → ℂ) (φ : (κ₁ → R) → ℂ) :
    (∀ j, α (eq.symm (Sum.inr j)) = 0) → (∀ j, β (eq.symm (Sum.inr j)) = 0) →
    schr ψ (α + ext0 eq a, β + ext0 eq b) (prodVac eq A φ) =
      prodVac eq (schr ψ (fun i => α (eq.symm (Sum.inl i)), fun i => β (eq.symm (Sum.inl i))) A) (schr ψ (a, b) φ) := by sorry
