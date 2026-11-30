-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lt_gap_of_consec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:26.783843+00:00
-- url     : https://prove2.me/submissions/3d1a321a-0d2e-4fa9-b198-a8069e35d22e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Theorems.hex_51.hex_00.Thm_Formalism_MainNotions_BridgeLemma_gap_of_consec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {N : ℕ} (lam : Fin N → ℝ) (G : ℝ) (hG : 0 ≤ G)
    (h : ∀ (i : Fin N) (h : i.1 + 1 < N), G < lam i - lam ⟨i.1 + 1, h⟩) (a b : Fin N) (hlt : a < b) :
    G < lam a - lam b := by
  have hab : a.1 < b.1 := hlt
  have hb := b.2
  have hd : a.1 + (b.1 - a.1 - 1) + 1 < N := by omega
  have key := gap_of_consec lam G hG h (b.1 - a.1 - 1) a hd
  have e : (⟨a.1 + (b.1 - a.1 - 1) + 1, hd⟩ : Fin N) = b :=
    Fin.ext (by show a.1 + (b.1 - a.1 - 1) + 1 = b.1; omega)
  rwa [e] at key
end Formalism.MainNotions.BridgeLemma
