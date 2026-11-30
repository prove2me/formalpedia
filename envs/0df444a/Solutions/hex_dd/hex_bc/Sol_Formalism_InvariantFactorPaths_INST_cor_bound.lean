-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.cor_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:59.139365+00:00
-- url     : https://prove2.me/submissions/53364042-b8d0-4e4e-be6f-fd735b4e39c4

import Definitions.hex_05.hex_55.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SpreadSquare
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST
open Formalism.GradedWeylDivisibility Formalism.GM.M Formalism.GM.DimensionMonotonicity Formalism.InvariantFactorPaths.PW
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
namespace Formalism.InvariantFactorPaths.INST
theorem _root_.solution (hw : SwpWt) (ν : Fin n → ℕ) (l : ℕ) (hS : Spread ℚ_[p] r n ν l) :
    ∀ (μ μ' : Fin r → ℤ) (x y : MvPolynomial (Fin n × Fin r) ℚ_[p]), x ≠ 0 → y ≠ 0 →
      x ∈ swappedDualWeyl p r n ν → y ∈ swappedDualWeyl p r n ν → (GR p r ν).IsWt μ x → (GR p r ν).IsWt μ' y →
      ∀ c, |μ' c - μ c| ≤ (l : ℤ) := by
  rintro μ μ' x y hx0 hy0 ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hμ hμ' c
  have hf0 : f ≠ 0 := fun h => hx0 (by rw [h, map_zero])
  have hg0 : g ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty).mpr hf0
  obtain ⟨m', hm'⟩ := (MvPolynomial.support_nonempty).mpr hg0
  have e1 := (hw p r n ν μ f).mp hμ m hm c
  have e2 := (hw p r n ν μ' g).mp hμ' m' hm' c
  have i1 := hS f hf g hg m hm m' hm' c
  have i2 := hS g hg f hf m' hm' m hm c
  rw [← e1, ← e2, abs_le]
  constructor <;> omega
end Formalism.InvariantFactorPaths.INST
