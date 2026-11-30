-- Prove2me | Theorems.hex_0d.hex_6a.Thm_P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c
-- name    : P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:46:25.296542+00:00
-- url     : https://prove2.me/theorems/0d6a1804-4a65-422c-9df7-8e0418418c1c
-- title:
--   P2 M Formalism Main Notions Lemma BAlt map Psi  63d805e8cd9c: P2 M Formalism Main Notions Lemma BAlt map Psi  63d805e8cd9c
-- statement:
--   The P2 M Formalism Main Notions Lemma BAlt map Psi  63d805e8cd9c construction uses the P2 M Formalism Main Notions Lemma BAlt map Psi  63d805e8cd9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L45-L48

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {N n : ℕ}
    (mu : Fin (N + 1) → Fin n → ℤ) (I : ℤ → Finset (Fin n)) :
    MvPolynomial.map φ (Psi R mu I) = Psi R' mu I := by sorry

alias «Formalism».«MainNotions».«LemmaBAlt».«map_Psi'» := P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c
