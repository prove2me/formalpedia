-- Prove2me | Theorems.hex_24.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_key_minor_dvd
-- name    : Formalism.MainNotions.ColumnSystems.Pf.key_minor_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:02:10.307475+00:00
-- url     : https://prove2.me/theorems/24eca1c7-9257-5582-ba73-bdb4f7c30c44
-- title:
--   Pf: key minor dvd
-- statement:
--   The Pf construction uses the key minor dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L132-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/KeyMinorDvd.lean#L132-L155

import Definitions.hex_fe.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyOne
import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.ColumnSystems.Pf.key_minor_dvd {A : Type} [CommRing A] (p : ℕ) (hp : p.Prime) (w : A) (hw : w ^ 2 = (p : A)) (k e : ℕ)
    (u u' : Fin (k + 1) → A) (M N' : Fin (k + 1) → Fin (k + 1) → A)
    (hMN : ∀ b a, ∃ T, M b a ^ (p ^ e) = N' b a + p * T)
    (hu : ∀ b, b ≠ 0 → w ∣ u b) (hu' : ∀ b, b ≠ 0 → w ∣ u' b) (c : Fin (k + 1)) :
    w ∣ (∑ b, u' b * N' b c) * (∑ b, u b * M b 0) ^ (p ^ e) - (∑ b, u' b * N' b 0) * (∑ b, u b * M b c) ^ (p ^ e) := by sorry
