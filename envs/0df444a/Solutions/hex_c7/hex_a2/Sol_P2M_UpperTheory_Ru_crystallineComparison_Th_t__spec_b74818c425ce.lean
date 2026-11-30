-- Prove2me | solution 1 for P2M_UpperTheory_Ru_crystallineComparison_Th_t__spec_b74818c425ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:20.663199+00:00
-- url     : https://prove2.me/submissions/c2d3da11-0dea-49e5-8f87-58ae3ddd77bc

import Definitions.hex_13.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_ZeroPull
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_14.hex_32.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TPullTMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
namespace UpperTheory.Ru.crystallineComparison.Th
theorem _root_.solution (P : C ⥤ Type) (S : ShortComplex (Coef C)) (h : S.ShortExact) (n : ℕ)
    (y : (cx (elF P (zm S.X₂))).X n) (x : (cx (elF P (zm S.X₁))).X (n + 1)) (hz) (hx)
    (e : (elCoef P (zmMap S.f)).hom.f (n + 1) x = (cx (elF P (zm S.X₂))).d n y) :
    tδ P S h n ((cx (elF P (zm S.X₃))).cls ((elCoef P (zmMap S.g)).hom.f n y) hz) = (cx (elF P (zm S.X₁))).cls x hx :=
  (Classical.choose_spec (les_ex P S h)).1 n y x hz hx e
end UpperTheory.Ru.crystallineComparison.Th
