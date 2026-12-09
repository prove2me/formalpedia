-- Prove2me | Theorems.hex_32.hex_09.Thm_GlobalTheory_MassLift_key
-- name    : GlobalTheory.MassLift.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:54:59.807504+00:00
-- url     : https://prove2.me/theorems/320915a5-df1d-5cd7-9993-8998f83d408b
-- title:
--   Mass Lift: key
-- statement:
--   The Mass Lift construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryLiftInThetaGroup.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryLiftInThetaGroup.lean#L12-L39

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_19.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroup
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLift
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain
open scoped Matrix

theorem GlobalTheory.MassLift.key {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (c : E ≃ₐ[F] E) (σ : E →ₐ[F] E) (hσ : ∀ x, σ x = c x) {n r : ℕ} (h : n = r)
    (J : Matrix (Fin n) (Fin n) E) (s : Matrix (Fin r) (Fin r) (GlobalTheory.AdLat.RA F E))
    (hs : GlobalTheory.UCls.IsUA c (Matrix.transpose (J.submatrix (Fin.cast h.symm) (Fin.cast h.symm))) s) :
    IsUnit (s.submatrix (Fin.cast h) (Fin.cast h)).det ∧
    Formalism.UG.cT (sigR (FiniteAdeleRing (𝓞 F) F) σ) (s.submatrix (Fin.cast h) (Fin.cast h)) *
      JR (FiniteAdeleRing (𝓞 F) F) J * s.submatrix (Fin.cast h) (Fin.cast h) = JR (FiniteAdeleRing (𝓞 F) F) J := by sorry
