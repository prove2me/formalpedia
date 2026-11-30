-- Prove2me | Theorems.hex_35.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_rename
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Gen.jp_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:24.577681+00:00
-- url     : https://prove2.me/theorems/35b63a4c-d070-5f6f-a1bb-9ef83b50a070
-- title:
--   Gen: jp rename
-- statement:
--   The Gen construction uses the jp rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FacEmbDomain.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FacEmbDomain.lean#L17-L28

import Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.MainNotions.FormalGroupSystem.Pf.Gen

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Gen.jp_rename {K A Pl : Type} [CommRing K] [CommRing A] [Algebra K A] {ι : Pl → Type} (v : Pl)
    (P : MvPolynomial (ι v) A) (g : MvPowerSeries (ι v) K) :
    jp (MvPolynomial.rename (Sigma.mk v) P) (atP v g) = jp P g := by sorry
