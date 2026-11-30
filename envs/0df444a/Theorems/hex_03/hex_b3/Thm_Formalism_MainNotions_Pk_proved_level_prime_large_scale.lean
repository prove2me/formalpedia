-- Prove2me | Theorems.hex_03.hex_b3.Thm_Formalism_MainNotions_Pk_proved_level_prime_large_scale
-- name    : Formalism.MainNotions.Pk.proved_level_prime_large_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:06:42.793084+00:00
-- url     : https://prove2.me/theorems/03b3e502-1bce-55fd-8fe6-408fb5e5aeb9
-- title:
--   Pk: proved level prime large scale
-- statement:
--   The Pk construction uses the proved level prime large scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LatticeIndexTer.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LatticeIndexTer.lean#L50-L54

import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Definitions.hex_59.hex_b0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLn
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ed.hex_3f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVi
import Definitions.hex_e5.hex_95.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVq
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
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
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.Pk.proved_level_prime_large_scale {crystallineComparison : ℝ} (hT : TuSize Fm) (hDl : J.DlSize Fm) (h : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, product_first_zeroth_parts.Conclusion₂ (Fm.D x i) u crystallineComparison := by sorry
