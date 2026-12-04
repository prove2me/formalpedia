-- Prove2me | solution 1 for GlobalTheory.OpenFiniteIndex.finiteIndex_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:56.085076+00:00
-- url     : https://prove2.me/submissions/ba98489f-f8dc-40e7-8cc2-a7e4a7534ded

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexOfIsOpenAbsGaloisFinExt
import Theorems.hex_5d.hex_d7.Thm_GlobalTheory_OpenFiniteIndex_compactSpace_fixing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
open GlobalTheory GlobalTheory.OpenFiniteIndex
namespace GlobalTheory.OpenFiniteIndex
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (H : Subgroup ↥(GK K)),
    IsOpen (H : Set ↥(GK K)) → H.FiniteIndex := by
  intro l _ K H hH
  haveI := compactSpace_fixing l K
  haveI : Finite (↥(GK K) ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  exact Subgroup.finiteIndex_of_finite_quotient
end GlobalTheory.OpenFiniteIndex
