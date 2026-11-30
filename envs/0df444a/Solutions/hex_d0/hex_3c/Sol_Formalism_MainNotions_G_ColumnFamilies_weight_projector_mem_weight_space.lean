-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.weight_projector_mem_weight_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:05:45.717342+00:00
-- url     : https://prove2.me/submissions/cc4ca66c-adff-49ee-bbef-83f7321d23b4

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ed.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ToralGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
    (htop : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤) (mu : Fin n → ℤ) (e : Module.End K V) (he : IsWtProj E mu e)
    (x : V) : e x ∈ weightSp E mu := by
  have hx : x ∈ ⨆ mu : Fin n → ℤ, weightSp E mu := by rw [htop]; trivial
  refine Submodule.iSup_induction (fun nu => weightSp E nu) (motive := fun y => e y ∈ weightSp E mu) hx ?_ ?_ ?_
  · intro nu y hy
    by_cases h : nu = mu
    · subst h
      rw [he.1 y hy]
      exact hy
    · rw [he.2 nu h y hy]
      exact zero_mem _
  · rw [map_zero]
    exact zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb
end Formalism.MainNotions.G.ColumnFamilies
