-- Prove2me | Theorems.hex_0f.hex_13.Thm_Formalism_MainNotions_BlochKatoDuality_Br_zl_int
-- name    : Formalism.MainNotions.BlochKatoDuality.Br.zl_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:09:34.127899+00:00
-- url     : https://prove2.me/theorems/0f13ca58-0a43-51e4-bc2d-696ddd2858ea
-- title:
--   Br: zl int
-- statement:
--   The Br construction uses the zl int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L1334-L1359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RamificationTwoAndConjugationAtQAndD.lean#L1334-L1359

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]

theorem Formalism.MainNotions.BlochKatoDuality.Br.zl_int (hO : GoodO (Qp := ℚ_[l]) LL O) (c : ℚ_[l]) (hc : ‖c‖ ≤ 1) :
    ∃ b : O, algebraMap ℚ_[l] LL c = algebraMap O LL b := by sorry
