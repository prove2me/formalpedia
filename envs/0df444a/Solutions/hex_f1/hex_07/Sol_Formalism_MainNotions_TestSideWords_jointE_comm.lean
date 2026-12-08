-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.jointE_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:07:42.909602+00:00
-- url     : https://prove2.me/submissions/f1312d88-65f2-421a-82f0-b4638ff8768b

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
variable {E ee}
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu) (ka : ι → Fin n → ℤ) :
    ∀ x ∈ (Finset.univ : Finset ι).toList.map (fun i => ee i (ka i)),
      ∀ y ∈ (Finset.univ : Finset ι).toList.map (fun i => ee i (ka i)), x * y = y * x := by
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i', -, rfl⟩ := List.mem_map.1 hy
  exact hcomm i i' _ _
end Formalism.MainNotions.TestSideWords
