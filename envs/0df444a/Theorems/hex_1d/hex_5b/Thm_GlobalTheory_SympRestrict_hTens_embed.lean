-- Prove2me | Theorems.hex_1d.hex_5b.Thm_GlobalTheory_SympRestrict_hTens_embed
-- name    : GlobalTheory.SympRestrict.hTens_embed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:14:21.773514+00:00
-- url     : https://prove2.me/theorems/1d5b38e3-35ef-5b24-8bd0-93821e7b98cf
-- title:
--   Symp Restrict: h Tens embed
-- statement:
--   The Symp Restrict construction uses the h Tens embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqTrace.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqTrace.lean#L27-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_2b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqTrace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.SympRestrict

theorem GlobalTheory.SympRestrict.hTens_embed {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β β₁ : Type} [Fintype α]
    [Fintype β] [Fintype β₁] (JA : Matrix α α A) (JB : Matrix β β A) (JB₁ : Matrix β₁ β₁ A) (ι : Matrix β β₁ A)
    (h : ιᵀ * JB * ι.map c = JB₁) (z z' : Matrix α β₁ A) :
    GlobalTheory.WeilM.hTens c JA JB (z * ιᵀ) (z' * ιᵀ) = GlobalTheory.WeilM.hTens c JA JB₁ z z' := by sorry
