-- Prove2me | Theorems.hex_02.hex_c5.Thm_Formalism_RepresentationBoundsCohomology_JT_transport
-- name    : Formalism.RepresentationBoundsCohomology.JT.transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:06:39.470886+00:00
-- url     : https://prove2.me/theorems/02c54288-7a3e-4a3a-9e9f-91154126c736
-- title:
--   JT: transport
-- statement:
--   The JT construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/MemAnnih.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/MemAnnih.lean#L9-L12

import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.JT.transport {ℓ : ℕ} [Fact ℓ.Prime] (O : Type) [CommRing O] {X : Type} [AddCommGroup X]
    [Module O X] {Y : Type} [AddCommGroup Y] [Module ℤ_[ℓ] Y] (b : Y →+ X) (c : ℕ) (y : Y) :
    b (((ℓ : ℤ_[ℓ]) ^ c) • y) = ((ℓ : O) ^ c) • b y := by sorry
