-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.covolume_standardLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:06.2879+00:00
-- url     : https://prove2.me/submissions/db1a3871-7fc8-4aa1-bf30-a562fea7cad9

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (r : ℕ) :
    ZLattice.covolume (lat0 K r) = (ZLattice.covolume (mixedEmbedding.integerLattice K)) ^ r := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (lat0 K r) volume
      (ZSpan.isAddFundamentalDomain (latB K r) volume),
    ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (mixedEmbedding.fundamentalDomain_integerLattice K)]
  have : ZSpan.fundamentalDomain (latB K r) =
      Set.pi univ fun _ => ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
    ext y
    simp only [ZSpan.mem_fundamentalDomain, latB, Pi.basis_repr, Sigma.forall, mem_pi, mem_univ,
      true_implies]
  rw [this, measureReal_def, volume_pi_pi, ENNReal.toReal_prod, measureReal_def]
  simp
end ReciprocityTheory.GeometryOfNumbersTheory
