-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_top_le_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:35.536136+00:00
-- url     : https://prove2.me/submissions/b46c6cc0-da03-44f3-af00-642db1009390

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Theorems.hex_b5.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_char_mem_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution [Finite T] : dualOrder (⊤ : Subalgebra R (T → R)) ≤ muOrder R (T →* Rˣ) := by
  classical
  cases nonempty_fintype T
  refine Algebra.adjoin_le ?_
  rintro g ⟨l, hl⟩
  have : g = ∑ t : T, l ⟨Pi.single t 1, trivial⟩ • fun χ : T →* Rˣ => ((evChar t χ : Rˣ) : R) := by
    funext χ
    rw [hl χ trivial]
    have e : (⟨fun t => ((χ t : Rˣ) : R), trivial⟩ : (⊤ : Subalgebra R (T → R))) =
        ∑ t : T, ((χ t : Rˣ) : R) • ⟨Pi.single t 1, trivial⟩ := by
      apply Subtype.ext
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    simp [Finset.sum_apply, evChar, mul_comm]
  rw [this]
  exact Subalgebra.sum_mem _ fun t _ => Subalgebra.smul_mem _ (char_mem_mu (evChar t)) _
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
