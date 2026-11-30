-- Prove2me | Theorems.hex_01.hex_17.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_J_rename
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.eb_J_rename
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:09:04.208186+00:00
-- url     : https://prove2.me/theorems/011771e4-e9c4-5693-b834-20685aba0404
-- title:
--   Pf: eb J rename
-- statement:
--   The Pf construction uses the eb J rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbWMapDomain.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbWMapDomain.lean#L58-L66

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_2b.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {σ κ τ τ' K : Type} [Field K]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.eb_J_rename (ε : κ → σ) (hε : Function.Injective ε) (F : MvPowerSeries σ K)
    (Q : MvPolynomial κ (MvPolynomial τ K)) : eb_J F (MvPolynomial.rename ε Q) = eb_J (resV ε F) Q := by sorry
