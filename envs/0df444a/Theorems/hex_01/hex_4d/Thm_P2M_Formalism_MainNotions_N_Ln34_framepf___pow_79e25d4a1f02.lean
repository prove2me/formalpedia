-- Prove2me | Theorems.hex_01.hex_4d.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___pow_79e25d4a1f02
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf___pow_79e25d4a1f02
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:45.642615+00:00
-- url     : https://prove2.me/theorems/014d90e8-73ad-5e5a-9bde-db97473c025d
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf   pow 79e25d4a1f02: P2 M Formalism Main Notions N Ln34 framepf   pow 79e25d4a1f02
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf   pow 79e25d4a1f02 construction uses the P2 M Formalism Main Notions N Ln34 framepf   pow 79e25d4a1f02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfDict.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfDict.lean#L78-L88

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {O : Type} [CommRing O] {n : ℕ}
variable (π' : LetA O n) (i : ZMod n) (hπ0 : PowerSeries.constantCoeff (π' i) = 0)
include hπ0

theorem P2M_Formalism_MainNotions_N_Ln34_framepf___pow_79e25d4a1f02 (g : PowerSeries O) (k : ℕ) :
    framepf_ι π' i (g ^ k) = letE i * framepf_ι π' i g ^ k := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_ι_pow» := P2M_Formalism_MainNotions_N_Ln34_framepf___pow_79e25d4a1f02
