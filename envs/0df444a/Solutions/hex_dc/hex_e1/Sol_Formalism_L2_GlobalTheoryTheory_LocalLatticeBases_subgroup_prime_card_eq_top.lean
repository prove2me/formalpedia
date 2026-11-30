-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.subgroup_prime_card_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:12:34.023971+00:00
-- url     : https://prove2.me/submissions/0ba6c684-431b-4612-b127-d5b67cb7592f

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_eb.hex_bb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ComplementSmulLocalExtensionMatrix
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain Formalism.UG Classical Matrix Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p)
    (H : AddSubgroup G) {y : G} (hy : y ∈ H) (hy0 : y ≠ 0) : H = ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact hp.ne_zero)
  have hd : Nat.card H ∣ p := hG ▸ AddSubgroup.card_addSubgroup_dvd_card H
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · exact absurd (AddSubgroup.mem_bot.1 ((AddSubgroup.eq_bot_of_card_eq H h) ▸ hy)) hy0
  · exact AddSubgroup.eq_top_of_card_eq H (h.trans hG.symm)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
