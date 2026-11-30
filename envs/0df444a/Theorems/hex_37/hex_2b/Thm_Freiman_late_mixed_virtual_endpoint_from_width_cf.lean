-- Prove2me | Theorems.hex_37.hex_2b.Thm_Freiman_late_mixed_virtual_endpoint_from_width_cf
-- name    : Freiman.late_mixed_virtual_endpoint_from_width_cf
-- status  : Proved
-- author  : @Koki Yamada
-- created : 2026-09-16T08:54:51.800765+00:00
-- url     : https://prove2.me/theorems/372befbf-f4fd-41d5-a06f-62389613049d
-- title:
--   Freiman late: mixed virtual-upper selected-mode identity
-- statement:
--   This is the virtual-upper case of the mixed-parity late endpoint identity. For a matching cover and a recorded late endpoint whose outward words have opposite length parity, write $w$ for the strictly wider physical side after appending those words to the normalized cover, or the left side in a width tie. If the requested endpoint direction equals the virtual-upper choice of $w$ — equivalently, if that side is even-length after the odd-left sign — then every selected mode whose bounds hold reconstructs the actual continued-fraction endpoint by extending $w$ by a virtual digit $1$ and reducing to an equal-parity source case. Strict complementary width tests select a unique orientation.
--
--   $$
--   \mathrm{lateActualEndpoint}(p,e)=\mathrm{lateActualValue}(p,e).
--   $$
-- source:
--   Freiman report, §15, printed source pages 140–144; restriction of Freiman.late_mixed_endpoint_from_width_cf to the virtual-upper branch of the mixed source list.

import Definitions.hex_a8.hex_cb.Def_Freiman_lateGeometry
import Mathlib.Tactic

set_option maxRecDepth 8000
set_option maxHeartbeats 0

open Freiman

theorem Freiman.late_mixed_virtual_endpoint_from_width_cf (hcf : ∀ (w : List ℕ+) (z : CertField), 0 ≤ certFieldVal z → certFieldVal (lowerHistoryCF w z) = prefixEval w (certFieldVal z)) (hw : LowerHistoryWidthLaw) (p : LowerPair) (e : LateEndpoint) (hm : lateMatches p e.right3) (hne1 : e.words.1 ≠ []) (hne2 : e.words.2 ≠ []) (hv : lateEndpointValid lateCatalog e) (hp : lowerHistoryWordParity (lateContext e.right3) e.words false ≠ lowerHistoryWordParity (lateContext e.right3) e.words true) (hvirt : e.upper = ! lowerHistoryWordParity (lateContext e.right3) e.words (decide (¬ lowerWidth ((lowerNormalize p).2 ++ e.words.2) ≤ lowerWidth ((lowerNormalize p).1 ++ e.words.1)))) : ∀ ids ∈ e.modes, lateHolds (lateBounds lateCatalog ids) (lateR p) (lateS p) (lateQ p) → lateActualEndpoint p e.words e.upper = lateActualValue p e.value := by
  sorry
