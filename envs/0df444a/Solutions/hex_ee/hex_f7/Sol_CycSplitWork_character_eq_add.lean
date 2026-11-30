-- Prove2me | solution 1 for CycSplitWork.character_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:14:11.991657+00:00
-- url     : https://prove2.me/submissions/e0d09bf2-f5c6-4f2b-9009-89e4c1b8f20c

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
namespace CycSplitWork
theorem _root_.solution {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (σ : Representation L G V) (W C : Subrepresentation σ) (hc : IsCompl W.toSubmodule C.toSubmodule)
    (g : G) : σ.character g = W.toRepresentation.character g + C.toRepresentation.character g := by
  classical
  let e := Submodule.prodEquivOfIsCompl W.toSubmodule C.toSubmodule hc
  have key : e.symm.conj (σ g) =
      LinearMap.prodMap (W.toRepresentation g) (C.toRepresentation g) := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
      LinearMap.prodMap_apply]
    rw [e.symm_apply_eq]
    show σ g ((x.1 : V) + (x.2 : V)) =
      ((W.toRepresentation g x.1 : W.toSubmodule) : V) + ((C.toRepresentation g x.2 : C.toSubmodule) : V)
    rw [map_add]
    rfl
  have h1 : σ.character g = LinearMap.trace L _ (e.symm.conj (σ g)) := by
    show LinearMap.trace L V (σ g) = _
    rw [LinearMap.trace_conj']
  rw [h1, key, LinearMap.trace_prodMap']
  rfl
end CycSplitWork
