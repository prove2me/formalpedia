-- Prove2me | Theorems.hex_44.hex_72.Thm_P2M_GlobalTheory_EqCovol_FullLevel_herm_sub_left__f6a37e4fc787
-- name    : P2M_GlobalTheory_EqCovol_FullLevel_herm_sub_left__f6a37e4fc787
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:03:52.87994+00:00
-- url     : https://prove2.me/theorems/44724856-b1a2-50cb-8f37-6f1a5ad54159
-- title:
--   P2 M Global Theory Eq Covol Full Level herm sub left  f6a37e4fc787: P2 M Global Theory Eq Covol Full Level herm sub left  f6a37e4fc787
-- statement:
--   The P2 M Global Theory Eq Covol Full Level herm sub left  f6a37e4fc787 construction uses the P2 M Global Theory Eq Covol Full Level herm sub left  f6a37e4fc787 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFullLevelGroupIffCongruenceLcm.lean#L14-L16

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_08.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcm
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.FullLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_EqCovol_FullLevel_herm_sub_left__f6a37e4fc787 {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (u v y : Fin r → E) :
    herm G (u - v) y = herm G u y - herm G v y := by sorry

alias «GlobalTheory».«EqCovol».«FullLevel».«herm_sub_left'» := P2M_GlobalTheory_EqCovol_FullLevel_herm_sub_left__f6a37e4fc787
