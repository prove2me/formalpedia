-- Prove2me | solution 1 for GlobalTheory.GeoLevel.ModHalf.cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:35:23.349942+00:00
-- url     : https://prove2.me/submissions/6910ba4f-7741-40b6-947c-260c0070cbd5

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.ModHalf
namespace GlobalTheory.GeoLevel.ModHalf
theorem _root_.solution {M : Type} [AddCommGroup M] (k : M →+ M) (N : ℕ) {p q s t w₁ w₂ w₃ : M}
    (e1 : p - q = N • w₁) (e2 : k q - s = N • w₂) (e3 : k p - t = N • w₃) :
    t - s = N • (k w₁ + w₂ - w₃) := by
  rw [smul_sub, smul_add, ← map_nsmul, ← e1, ← e2, ← e3, map_sub]; abel
end GlobalTheory.GeoLevel.ModHalf
