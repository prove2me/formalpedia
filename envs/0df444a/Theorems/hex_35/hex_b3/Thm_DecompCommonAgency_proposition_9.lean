-- Prove2me | Theorems.hex_35.hex_b3.Thm_DecompCommonAgency_proposition_9
-- name    : DecompCommonAgency.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:06.223757+00:00
-- url     : https://prove2.me/theorems/35b36ce9-6174-5040-a630-1598151a5dbf
-- title:
--   Proposition 9 -- nested or tree upgrade menus
-- statement:
--   Under MD-star, complement optimality, strict monotonicity, and partition symmetry, every base bundle has an induced singleton-versus-upgrade profile whose upgrade menu is nested or a Feng tree rooted at the complement and whose minimum price satisfies the half-surplus identities.
--   Differences from the source:
--   - reading: the corrupted text-layer glyph `b 2 b^c_1` -> `b` does not contain `b^c_1`; reason: confirmed from the PDF image.
-- source:
--   arXiv:2604.23971v1, Proposition 9, p. 22 (PDF 24)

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

theorem proposition_9 {r : ℕ} (B : BundlingModel r)
    (hincreasing : ∀ q : Bundle r × Bundle r,
      StrictMonoOn (B.gross q) (Icc B.lower B.upper))
    (hfirst : ∀ b1 : Bundle r,
      MDStar B b1 ∧
      (∀ b, virtualSurplus B (b1, b) B.lower ≤
        virtualSurplus B (b1, bundleComplement b1) B.lower) ∧
      (∀ b, virtualSurplus B (b1, b) B.lower =
          virtualSurplus B (b1, bundleComplement b1) B.lower →
        b = bundleComplement b1) ∧
      (∀ b, ¬ bundleComplement b1 ⊆ b →
        B.gross (b1, b) B.upper < B.gross (b1, bundleComplement b1) B.upper))
    (hsecond : ∀ b2 : Bundle r, ∀ t ∈ Icc B.lower B.upper,
      (∀ b, B.gross (b, b2) t ≤ B.gross (bundleComplement b2, b2) t) ∧
      (∀ b, virtualSurplus B (b, b2) t ≤
        virtualSurplus B (bundleComplement b2, b2) t) ∧
      StrictMonoOn (virtualSurplus B (bundleComplement b2, b2))
        (Icc B.lower B.upper))
    (hsym : PartitionSymmetric B) :
    ∀ b : Bundle r, ∃ p tstar : ℝ, ∃ M : Finset (Contract r),
      tstar ∈ Icc B.lower B.upper ∧ IsBundleMenu B M ∧
      IsBundlingP2IInduced B {(b, p)} M ∧
      IsNestedOrTreeRooted (M.image Prod.fst) (bundleComplement b) ∧
      HasMinimumPrice M p ∧
      p = B.gross (b, bundleComplement b) tstar / 2 ∧
      B.gross (b, bundleComplement b) tstar / 2 =
        (1 - B.F tstar) / B.density tstar *
          B.grossDeriv (b, bundleComplement b) tstar := by sorry

end DecompCommonAgency
