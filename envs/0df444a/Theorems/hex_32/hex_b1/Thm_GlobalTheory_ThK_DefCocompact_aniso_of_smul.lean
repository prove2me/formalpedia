-- Prove2me | Theorems.hex_32.hex_b1.Thm_GlobalTheory_ThK_DefCocompact_aniso_of_smul
-- name    : GlobalTheory.ThK.DefCocompact.aniso_of_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:38.681638+00:00
-- url     : https://prove2.me/theorems/32b1a224-344f-54c4-be8c-bcb1bc8bb673
-- title:
--   Def Cocompact: aniso of smul
-- statement:
--   The Def Cocompact construction uses the aniso of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionTheoryAnisotropicCompactQuotient.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionTheoryAnisotropicCompactQuotient.lean#L23-L33

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionTheoryAnisotropicCompactQuotient
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DefCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.DefCocompact.aniso_of_smul (hcm : IsCMExt F E σ) {n r s : ℕ} (J : Matrix (Fin n) (Fin n) E) (τ : E →+* ℂ) (a : ℂ)
    (h : HasSig (a • J.map τ) r s) (h0 : min r s = 0) (x : Fin n → E) (hx : form σ J x x = 0) : x = 0 := by sorry
