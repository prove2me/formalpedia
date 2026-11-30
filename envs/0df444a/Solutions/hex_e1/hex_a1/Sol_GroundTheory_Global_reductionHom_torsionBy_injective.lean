-- Prove2me | solution 1 for GroundTheory.Global.reductionHom_torsionBy_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:23.907892+00:00
-- url     : https://prove2.me/submissions/d738b6f0-e237-4aac-a234-289206494494

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Theorems.hex_91.hex_93.Thm_GroundTheory_Global_eq_of_reductionHom_eq_of_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [W.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
namespace GroundTheory.Global
theorem _root_.solution {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) :
    Function.Injective
      ((reductionHom K W).comp (AddSubgroup.torsionBy (curveK K W).Point n).subtype) :=
  fun P Q h => Subtype.ext (eq_of_reductionHom_eq_of_nsmul K W hn
    (AddSubgroup.torsionBy.nsmul_iff.mp P.2) (AddSubgroup.torsionBy.nsmul_iff.mp Q.2) h)
end GroundTheory.Global
