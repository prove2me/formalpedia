-- Prove2me | Theorems.hex_1d.hex_26.Thm_UpperTheory_V_AlgebraTools_vr_hom
-- name    : UpperTheory.V.AlgebraTools.vr_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:07.615366+00:00
-- url     : https://prove2.me/theorems/1d263693-23ba-54e0-826b-86e4a8b1b3b3
-- title:
--   Algebra Tools: vr hom
-- statement:
--   The Algebra Tools construction uses the vr hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ThetaDiag.lean#L162-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ThetaDiag.lean#L162-L212

import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InvAlg
import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_eb.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UnitsBasic
import Definitions.hex_9b.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ThetaDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.vr_hom :
    ∀ {B E : Type} [CommRing B] [Ring E] [Algebra B E] (T : TrInv B E) {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι → ι) (U : T.Units ι o) (p q : ι), p ≠ q → (∀ i, o i = p ∨ o i = q) → ∃ φ : E →ₐ[B] Matrix ι ι (U.oddForm p q).Ext, (∀ y, φ y = U.vr p q y) ∧ (∀ y, φ (T.st y) = (φ y)ᵀ) ∧ ∀ y, (φ y).trace = algebraMap B _ (T.tr y) := by sorry
