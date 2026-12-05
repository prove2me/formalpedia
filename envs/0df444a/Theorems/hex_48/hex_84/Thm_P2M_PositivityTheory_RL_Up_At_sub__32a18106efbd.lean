-- Prove2me | Theorems.hex_48.hex_84.Thm_P2M_PositivityTheory_RL_Up_At_sub__32a18106efbd
-- name    : P2M_PositivityTheory_RL_Up_At_sub__32a18106efbd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:49.33308+00:00
-- url     : https://prove2.me/theorems/488420e4-23dc-588e-85f5-f051d452a1cf
-- title:
--   P2 M Positivity Theory RL Up At sub  32a18106efbd: P2 M Positivity Theory RL Up At sub  32a18106efbd
-- statement:
--   The P2 M Positivity Theory RL Up At sub  32a18106efbd construction uses the P2 M Positivity Theory RL Up At sub  32a18106efbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieG.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieG.lean#L51-L52

import Mathlib
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_RL_Up_At_sub__32a18106efbd {M : Type} [AddCommGroup M] [Module (AF F) M] {a b : M} (ha : At (evI F) a) (hb : At (evI F) b) :
    At (evI F) (a - b) := by sorry

alias «PositivityTheory».«RL».«Up».«At».«sub'» := P2M_PositivityTheory_RL_Up_At_sub__32a18106efbd
