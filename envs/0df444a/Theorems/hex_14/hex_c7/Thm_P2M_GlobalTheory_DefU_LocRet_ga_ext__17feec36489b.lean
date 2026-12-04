-- Prove2me | Theorems.hex_14.hex_c7.Thm_P2M_GlobalTheory_DefU_LocRet_ga_ext__17feec36489b
-- name    : P2M_GlobalTheory_DefU_LocRet_ga_ext__17feec36489b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:07:43.749973+00:00
-- url     : https://prove2.me/theorems/14c76765-c752-5855-9fab-20e94177f351
-- title:
--   P2 M Global Theory Def U Loc Ret ga ext  17feec36489b: P2 M Global Theory Def U Loc Ret ga ext  17feec36489b
-- statement:
--   The P2 M Global Theory Def U Loc Ret ga ext  17feec36489b construction uses the P2 M Global Theory Def U Loc Ret ga ext  17feec36489b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousRetractionOntoUnitaryLocalPoints.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsContinuousRetractionOntoUnitaryLocalPoints.lean#L94-L98

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.LocRet
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E))
variable {w} {n : ℕ}

theorem P2M_GlobalTheory_DefU_LocRet_ga_ext__17feec36489b {g h : GA E n} (h1 : GeneralLinearGroup.map (pInf E) g = GeneralLinearGroup.map (pInf E) h)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 E), GeneralLinearGroup.map ((pLoc E v).comp (pFin E)) g =
      GeneralLinearGroup.map ((pLoc E v).comp (pFin E)) h) : g = h := by sorry

alias «GlobalTheory».«DefU».«LocRet».«ga_ext'» := P2M_GlobalTheory_DefU_LocRet_ga_ext__17feec36489b
