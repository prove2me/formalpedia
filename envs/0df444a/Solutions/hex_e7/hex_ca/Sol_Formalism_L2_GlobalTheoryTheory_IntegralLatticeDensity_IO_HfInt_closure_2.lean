-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:57.941186+00:00
-- url     : https://prove2.me/submissions/61816fc8-5599-49d4-84b9-717b26798f4e

import Mathlib
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Theorems.hex_d8.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_zero
import Theorems.hex_92.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_add
import Theorems.hex_f2.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_good_neg
import Theorems.hex_ba.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_zero_left
import Theorems.hex_17.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_zero_right
import Theorems.hex_40.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_neg_left
import Theorems.hex_ed.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_neg_right
import Theorems.hex_f0.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_left
import Theorems.hex_27.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_right
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
theorem _root_.solution (T : Tor D) (S : Set (VC D N N'))
    (h : ∀ x ∈ S, ∀ y ∈ S, Good D (Hf D T x y)) : HfInt T (AddSubgroup.closure S) := by
  have h1 : ∀ x ∈ AddSubgroup.closure S, ∀ y ∈ S, Good D (Hf D T x y) := by
    intro x hx y hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact h x hx y hy
    | zero => rw [Hf_zero_left]; exact good_zero
    | add x x' _ _ h1 h2 => rw [Hf_add_left]; exact good_add h1 h2
    | neg x _ h1 => rw [Hf_neg_left]; exact good_neg h1
  intro x hx y hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy => exact h1 x hx y hy
  | zero => rw [Hf_zero_right]; exact good_zero
  | add y y' _ _ h1 h2 => rw [Hf_add_right]; exact good_add h1 h2
  | neg y _ h1 => rw [Hf_neg_right]; exact good_neg h1
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
