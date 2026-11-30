-- Prove2me | Theorems.hex_16.hex_d9.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_embeddings_card_le_degree
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.embeddings_card_le_degree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:42:10.735354+00:00
-- url     : https://prove2.me/theorems/16d9bb7b-04e6-5265-a20f-a0d60210246e
-- title:
--   Universal Lift Frames: embeddings card le degree
-- statement:
--   The Universal Lift Frames construction uses the embeddings card le degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftRingMembership.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftRingMembership.lean#L110-L126

import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Definitions.hex_4c.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfG
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_47.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftRingMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.embeddings_card_le_degree (D : D7) (HW : HWOf D.loc) {l : ℕ} [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) :
    ∃ τs : Finset (↥K.1 →ₐ[ℚ_[l]] ↥LL.1), (∀ τ ζ, Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ → τ ∈ τs) ∧
      τs.card ≤ finrank ↥(K0 K) ↥K.1 := by sorry
