-- Prove2me | solution 1 for GlobalTheory.Harm.rowAdd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:13:38.188807+00:00
-- url     : https://prove2.me/submissions/322282e2-7127-422a-852d-0feffb6c853a

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) {r r' : Fin p ⊕ Fin q} (h : r ≠ r') (s s' : R) :
    (rowAdd t r r' (s + s') : Poly R T p q κ →ₐ[R] _) =
      (rowAdd t r r' s).comp (rowAdd t r r' s') := by
  refine MvPolynomial.algHom_ext fun ⟨t', r'', k⟩ => ?_
  by_cases e : t' = t ∧ r'' = r'
  · obtain ⟨rfl, rfl⟩ := e
    rw [AlgHom.comp_apply, rowAdd_X_self, rowAdd_X_self, map_add (rowAdd _ _ _ _), map_mul,
      rowAdd_X_self, rowAdd_X_of_ne _ _ _ (fun e => h e.2), algHom_C, algebraMap_eq, map_add]
    ring
  · rw [AlgHom.comp_apply, rowAdd_X_of_ne _ _ _ e, rowAdd_X_of_ne _ _ _ e, rowAdd_X_of_ne _ _ _ e]
end GlobalTheory.Harm
