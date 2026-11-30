-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.hypH_toData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:08:33.589876+00:00
-- url     : https://prove2.me/submissions/f3c832df-29e9-40cb-82fd-e6b11e827419

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_3f.hex_10.Thm_Formalism_MainNotions_PlaneGram_Br_zE_nxt
import Theorems.hex_5c.hex_65.Thm_Formalism_MainNotions_PlaneGram_Br_dLL_eq
import Theorems.hex_6f.hex_e7.Thm_Formalism_MainNotions_PlaneGram_Br_natCeil_le_two_mul_of_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution {CH : ℝ} (hCH : 26 ≤ CH) (h : Dt.Hyp CH) : (toData Dt).HypH p 13 := by
  intro j m i
  have key : ∀ (k : ZMod J) (_hk : k = zE J j + 1) (i : Fin (Dt.nch k)),
      (r : ℝ) * (Dt.dLL (zE J j) : ℝ) / (Dt.P (zE J j) m : ℝ) + 13 * (r : ℝ) * (⌈Dt.c⌉₊ : ℝ) ≤ Dt.sl k i := by
    rintro k rfl i
    have h1 := h (zE J j) m i
    have hc := natCeil_le_two_mul_of_one_le Dt.c Dt.one_le_c
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hc0 : (0 : ℝ) ≤ Dt.c := by linarith [Dt.one_le_c]
    have e1 : (r : ℝ) * (⌈Dt.c⌉₊ : ℝ) ≤ r * (2 * Dt.c) := mul_le_mul_of_nonneg_left hc hr
    have e2 : (26 : ℝ) * (r * Dt.c) ≤ CH * (r * Dt.c) := mul_le_mul_of_nonneg_right hCH (mul_nonneg hr hc0)
    nlinarith
  have := key (zE J ((toData Dt).nxt j)) (zE_nxt Dt j) i
  rw [dLL_eq]
  exact this
end Formalism.MainNotions.PlaneGram.Br
