-- Prove2me | Theorems.hex_46.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_exists_change
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.exists_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:02.400847+00:00
-- url     : https://prove2.me/theorems/46307509-0663-5823-b46b-14251c092fcf
-- title:
--   Col Val S: exists change
-- statement:
--   The Col Val S construction uses the exists change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L41-L61

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) (w : Pl.Pl) {n : ℕ}
  (Q : HLat LL) (e : Q.ι ≃ Fin n)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.exists_change (γ γ' : Matrix (Fin n) (Fin n) LL) (h : LocBasisG Pl w Q e γ) (h' : LocBasisG Pl w Q e γ') :
    ∃ k : Matrix (Fin n) (Fin n) (intW Pl w), γ = γ' * k.map (intW Pl w).subtype := by sorry
