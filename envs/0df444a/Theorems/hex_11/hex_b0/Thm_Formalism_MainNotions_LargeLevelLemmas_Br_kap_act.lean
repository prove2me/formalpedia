-- Prove2me | Theorems.hex_11.hex_b0.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_kap_act
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.kap_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:14:58.193193+00:00
-- url     : https://prove2.me/theorems/11b044da-2b4c-5310-83d5-1d9d14f66194
-- title:
--   Br: kap act
-- statement:
--   The Br construction uses the kap act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L386-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L386-L406

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (δ : Type*) [Fintype δ]
  [DecidableEq δ]

theorem Formalism.MainNotions.LargeLevelLemmas.Br.kap_act (B : Matrix δ δ O)
    (h : LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) δ) ≤
      (LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) δ)).comap
        (((B.map (algebraMap O (FractionRing O))).mulVecLin).restrictScalars O))
    (v : δ → KO O) :
    Submodule.mapQ _ _ (((B.map (algebraMap O (FractionRing O))).mulVecLin).restrictScalars O) h
        (kap O δ v) = kap O δ (relMap O (KO O) B v) := by sorry
