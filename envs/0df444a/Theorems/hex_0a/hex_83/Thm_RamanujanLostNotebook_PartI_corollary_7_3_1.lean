-- Prove2me | Theorems.hex_0a.hex_83.Thm_RamanujanLostNotebook_PartI_corollary_7_3_1
-- name    : RamanujanLostNotebook.PartI.corollary_7_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:10:06.505053+00:00
-- url     : https://prove2.me/theorems/0a839e9a-d29f-43be-bcc8-25a23207a4b3
-- title:
--   Rogers–Ramanujan limit
-- statement:
--   The classical Rogers–Ramanujan fraction R(e^{-x})=e^{-x/5}R(1,e^{-x}) tends to (√5−1)/2 as x tends to zero from above. Its generalized finite convergents converge to the positive real value used here for every x>0. R(a,e^{−x}) is the limit of 1/(1+a e^{−x}/(1+a e^{−2x}/(1+…))). Set ρ(a)=2/(1+√(1+4a)) and H_R=log(R/ρ).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Corollary 7.3.1, p. 192.

import Mathlib
import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem corollary_7_3_1 :
    (∀ x : ℝ, 0 < x → 0 < ch07RR 1 x ∧
      ch07CFConverges (ch07RRNumerator 1 x) (fun _ => 1) ((ch07RR 1 x : ℝ) : ℂ)) ∧
    Filter.Tendsto (fun x : ℝ => Real.exp (-x / 5) * ch07RR 1 x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt 5 - 1) / 2)) := by sorry
end RamanujanLostNotebook.PartI
