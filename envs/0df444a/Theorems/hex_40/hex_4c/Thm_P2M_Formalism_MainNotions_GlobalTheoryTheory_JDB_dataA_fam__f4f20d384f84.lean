-- Prove2me | Theorems.hex_40.hex_4c.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataA_fam__f4f20d384f84
-- name    : P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataA_fam__f4f20d384f84
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:58.194127+00:00
-- url     : https://prove2.me/theorems/404c03df-10e1-5d12-bb31-7db8025f62a6
-- title:
--   P2 M Formalism Main Notions Global Theory Theory JDB data A fam  f4f20d384f84: P2 M Formalism Main Notions Global Theory Theory JDB data A fam  f4f20d384f84
-- statement:
--   The P2 M Formalism Main Notions Global Theory Theory JDB data A fam  f4f20d384f84 construction uses the P2 M Formalism Main Notions Global Theory Theory JDB data A fam  f4f20d384f84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L365-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L365-L378

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataA_fam__f4f20d384f84 {eps : ℝ} (Fm : FamP eps) (x : ℝ) (h3 : (44 : ℝ) ^ 4 ≤ x) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    StandardLattice.DataA (Fm.D x i) (Fm.L x i).sc (max 5 (Fm.CYL + 1)) (Fm.CYL + 1) (((Fm.D x i).s.Del : ℚ) : ℝ)
      (fun j ρ => wj (Fm.D x i) (j + 1) ρ) := by sorry

alias «Formalism».«MainNotions».«GlobalTheoryTheory».«JDB».«dataA_fam'» := P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataA_fam__f4f20d384f84
