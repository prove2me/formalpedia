-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Fib.stabilizer_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:21:13.105606+00:00
-- url     : https://prove2.me/submissions/f843bb03-3429-4a69-a296-852c5adb9aa3

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
import Theorems.hex_1d.hex_b5.Thm_Formalism_MainNotions_Gaps_CC_Fib_Gam_eq_bot_iff
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]
namespace Formalism.MainNotions.Gaps.CC.Fib
theorem _root_.solution {Γ K U : Subgroup G} (hUK : U ≤ K) (g : G)
    (htriv : ∀ k : K, Gam Γ U (g * k) = ⊥) (y : K ⧸ U.subgroupOf K) :
    stabilizer (Gam Γ K g) y = ⊥ := by
  induction y using QuotientGroup.induction_on with
  | H k =>
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have h1 := mem_Gam.1 (stabEquiv hUK g k ⟨x, hx⟩).2
  rw [stabEquiv_coe] at h1
  exact Subtype.ext (Gam_eq_bot_iff.1 (htriv k) _ h1.1 h1.2)
end Formalism.MainNotions.Gaps.CC.Fib
