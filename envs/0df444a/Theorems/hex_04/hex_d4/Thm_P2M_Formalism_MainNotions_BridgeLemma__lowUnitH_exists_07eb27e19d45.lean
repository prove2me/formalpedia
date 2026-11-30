-- Prove2me | Theorems.hex_04.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__lowUnitH_exists_07eb27e19d45
-- name    : P2M_Formalism_MainNotions_BridgeLemma__lowUnitH_exists_07eb27e19d45
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:02.964134+00:00
-- url     : https://prove2.me/theorems/04d47943-6661-59cc-8fa1-38cd261a6a65
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  low Unit H exists 07eb27e19d45: P2 M Formalism Main Notions Bridge Lemma  low Unit H exists 07eb27e19d45
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  low Unit H exists 07eb27e19d45 construction uses the P2 M Formalism Main Notions Bridge Lemma  low Unit H exists 07eb27e19d45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselBoundFamilyOfDoubleCoset.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselBoundFamilyOfDoubleCoset.lean#L53-L62

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₄
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates

theorem P2M_Formalism_MainNotions_BridgeLemma__lowUnitH_exists_07eb27e19d45 {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}
    (hσ : IsDSHpk k r ε lam σ) : ∃ w0 : H, IsLowUnitH k r ε lam σ w0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₄».«lowUnitH_exists» := P2M_Formalism_MainNotions_BridgeLemma__lowUnitH_exists_07eb27e19d45
