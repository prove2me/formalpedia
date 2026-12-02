-- Prove2me | Theorems.hex_26.hex_16.Thm_Formalism_MainNotions_Pk_linkGLOBAL_pk
-- name    : Formalism.MainNotions.Pk.linkGLOBAL_pk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:43:49.017185+00:00
-- url     : https://prove2.me/theorems/26160f9a-6a90-5edb-bdd2-012beec5eeec
-- title:
--   Pk: link GLOBAL pk
-- statement:
--   The Pk construction uses the link GLOBAL pk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LinkGLOBALPk.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LinkGLOBALPk.lean#L39-L45

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Theorems.hex_a9.hex_86.Thm_Formalism_MainNotions_linkGLOBAL_pk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory

theorem Formalism.MainNotions.Pk.linkGLOBAL_pk (𝒞 : FamClass) (Cabs C0 eL C3 crystallineComparison C22 : ℝ) (hCabs : 0 ≤ Cabs) (heL : 0 ≤ eL) (hC0 : 1 ≤ C0)
    (h : FamGL 𝒞 C0 eL C3 crystallineComparison C22) :
    Closed 𝒞 fun Fm CH => Fm.CoverAll → TuSize Fm → DGamSize Fm → LinkGLOBAL Fm Cabs CH C0 Cabs eL := by sorry
