-- Prove2me | Theorems.hex_23.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_span_iInter
-- name    : Formalism.MainNotions.ColumnSystems.Pf.mem_span_iInter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:57:47.224134+00:00
-- url     : https://prove2.me/theorems/23f2cb73-fe3e-5c56-99a5-bf523f216918
-- title:
--   Pf: mem span i Inter
-- statement:
--   The Pf construction uses the mem span i Inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CardEqChainSum.lean#L84-L96

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem Formalism.MainNotions.ColumnSystems.Pf.mem_span_iInter {b : ι → V} (hli : LinearIndependent R b) {q : ℕ} (s : Fin q → Set ι) {G : V}
    (hG : G ∈ Submodule.span R (Set.range b)) (h : ∀ k, G ∈ Submodule.span R (b '' s k)) :
    G ∈ Submodule.span R (b '' {x | ∀ k, x ∈ s k}) := by sorry
