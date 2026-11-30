-- Prove2me | Theorems.hex_00.hex_38.Thm_Formalism_RepresentationBoundsCohomology_JL_natCast_pow_smul
-- name    : Formalism.RepresentationBoundsCohomology.JL.natCast_pow_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:08:08.960369+00:00
-- url     : https://prove2.me/theorems/00388b55-6e42-5a8b-86d3-023ed1a39068
-- title:
--   JL: nat Cast pow smul
-- statement:
--   The JL construction uses the nat Cast pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L10-L13

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Theorems.hex_7c.hex_64.Thm_Formalism_RepresentationBoundsCohomology_N2_natCast_pow_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JL.natCast_pow_smul (ℓ : ℕ) [Fact ℓ.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O]
    {H : Type*} [AddCommGroup H] [Module O H] [Module ℤ_[ℓ] H] [IsScalarTower ℤ_[ℓ] O H]
    (e : ℕ) (x : H) : ((ℓ : ℤ_[ℓ]) ^ e) • x = ((ℓ : O) ^ e) • x := by sorry
