-- Prove2me | Theorems.hex_19.hex_10.Thm_Formalism_MainNotions_TestSideCounting_tr_tens_int
-- name    : Formalism.MainNotions.TestSideCounting.tr_tens_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:03.215489+00:00
-- url     : https://prove2.me/theorems/1910d190-477a-53ef-a7b3-b3199cf1be91
-- title:
--   Test Side Counting: tr tens int
-- statement:
--   The Test Side Counting construction uses the tr tens int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L66-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L66-L93

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_20.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.MainNotions.TestSideCounting.tr_tens_int (O Kf : Type) [CommRing O] [Field Kf] [Algebra O Kf] (m : ℕ) (lam : S → Fin (m + 1) → ℤ)
    (M : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hM : ∀ s, IsUnit (M s).det)
    (y : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf)
    (hy : y ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (lam s) (M s))) :
    ∃ R : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) O,
      (∏ s, (M s).det ^ (lam s (Fin.last m))) • blockAct Kf M y = map (algebraMap O Kf) R := by sorry
