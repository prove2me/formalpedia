-- Prove2me | Theorems.hex_3f.hex_01.Thm_DecompCommonAgency_proposition_8
-- name    : DecompCommonAgency.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:05.200995+00:00
-- url     : https://prove2.me/theorems/3f0199af-72e7-54ac-b078-3297bb8d82b8
-- title:
--   Proposition 8 -- characterization of induced bundling menus (corrected: null-set items)
-- statement:
--   Cross-matched `B^2_*` menus at the common half-surplus price are induced. Conversely, if every bundle has a `B^2_*` partner, an induced pair admits inducing mechanisms that cross-match every menu item and satisfy the common price identity on every item selected by a positive-measure set of types.
--   Differences from the source:
--   - correction: the printed converse asserts the price identity even for items selected only on a null set -> Lean retains cross-matching for every item but requires the price identity only for positive-measure preimages under the inducing mechanisms; reason: footnote 15 explicitly says null-set price deviations are unrestricted.
-- source:
--   arXiv:2604.23971v1, Proposition 8, p. 21 (PDF 23)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem proposition_8 {r : ℕ} (B : BundlingModel r)
    (M1 M2 : Finset (Contract r)) (tstar G W : ℝ)
    (hM1 : IsBundleMenu B M1) (hM2 : IsBundleMenu B M2)
    (htstar : tstar ∈ Icc B.lower B.upper)
    (hincreasing : ∀ q : Bundle r × Bundle r,
      StrictMonoOn (B.gross q) (Icc B.lower B.upper) ∧
      StrictMonoOn (virtualSurplus B q) (Icc B.lower B.upper))
    (hstar : (B2Star B).Nonempty)
    (hgross : IsGrossMaximum B tstar G)
    (hvirtual : IsVirtualMaximum B tstar W)
    (hhalf : G / 2 = W) :
    (CrossMatchedAtPrice B M1 M2 G → IsBundlingP2IInduced B M1 M2) ∧
    (EveryBundlePaired B →
      IsBundlingP2IInduced B M1 M2 →
      ∃ φ1 φ2 : ℝ → Option (Contract r),
        IsBundlingInducingPair B M1 M2 φ1 φ2 ∧
        CrossMatchedAtPriceModuloNull B M1 M2 φ1 φ2 G) := by sorry

end DecompCommonAgency
