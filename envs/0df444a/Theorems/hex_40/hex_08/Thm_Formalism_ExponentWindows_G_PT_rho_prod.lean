-- Prove2me | Theorems.hex_40.hex_08.Thm_Formalism_ExponentWindows_G_PT_rho_prod
-- name    : Formalism.ExponentWindows.G.PT.rho_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:58.895829+00:00
-- url     : https://prove2.me/theorems/4008aecc-8524-41d2-874c-ee516929c7a2
-- title:
--   PT: rho prod
-- statement:
--   The PT construction uses the rho prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1118-L1132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1118-L1132

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {O : Type} [CommRing O] {B : E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  {S : E.LevelData L c ell Λ r} {LL : Type} [Field LL] [Algebra O LL]
  {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.PT.rho_prod (R : LevelModel S LL Ks Δ D) (hb : R.K1b) (hu : R.UnitsAt) (s : ℕ) (hs : s < ell)
    (a : ℕ → ℕ) : ∃ ε : (PowerSeries (Ks s))ˣ,
      R.ρ s (∏ s' ∈ Finset.range ell, B.p s' ^ a s') =
        (ε : PowerSeries (Ks s)) * PowerSeries.X ^ a s := by sorry
