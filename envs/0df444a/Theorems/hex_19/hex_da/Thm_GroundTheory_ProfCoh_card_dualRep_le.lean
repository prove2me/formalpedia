-- Prove2me | Theorems.hex_19.hex_da.Thm_GroundTheory_ProfCoh_card_dualRep_le
-- name    : GroundTheory.ProfCoh.card_dualRep_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:14.684233+00:00
-- url     : https://prove2.me/theorems/19da55ee-1901-5a63-8673-9026536acb41
-- title:
--   Prof Coh: card dual Rep le
-- statement:
--   The Prof Coh construction uses the card dual Rep le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L40-L46

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable {D M : Rep.{u} (ULift.{u} ℤ) G}

theorem GroundTheory.ProfCoh.card_dualRep_le [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) [Finite M] :
    Nat.card (dualRep D M) ≤ Nat.card M := by sorry
