-- Prove2me | Theorems.hex_31.hex_28.Thm_Formalism_L2_SG_Pf_StabilizerMassQuotient_card_stab_of_orbitRel
-- name    : Formalism.L2.SG.Pf.StabilizerMassQuotient.card_stab_of_orbitRel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:29:21.025005+00:00
-- url     : https://prove2.me/theorems/31289c1c-ba7d-4441-90d0-5a2ea1239b00
-- title:
--   Stabilizer Mass Quotient: card stab of orbit Rel
-- statement:
--   The Stabilizer Mass Quotient construction uses the card stab of orbit Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerMassQuotient.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerMassQuotient.lean#L28-L33

import Mathlib
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerMassQuotient
variable (Γ : Type*) [Group Γ]
variable {Γ}

theorem Formalism.L2.SG.Pf.StabilizerMassQuotient.card_stab_of_orbitRel {A : Type*} [MulAction Γ A] {a a' : A} (h : MulAction.orbitRel Γ A a' a) :
    Nat.card (MulAction.stabilizer Γ a') = Nat.card (MulAction.stabilizer Γ a) := by sorry
