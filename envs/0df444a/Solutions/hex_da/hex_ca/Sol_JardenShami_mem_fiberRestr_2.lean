-- Prove2me | solution 2 for JardenShami.mem_fiberRestr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:43:59.610126+00:00
-- url     : https://prove2.me/submissions/3087db3e-b6b7-422b-95b1-84fc9df20e0c

import Definitions.hex_a3.hex_63.Def_MyResearchesLLMLean_JardenShami_Section3
import Mathlib.Data.Sym.Sym2.Order
import Definitions.hex_ac.hex_b2.Def_MyResearchesLLMLean_JardenShami_Section4
set_option autoImplicit true
open Cardinal
universe u v w
noncomputable section
open JardenShami
open Tree
variable {κ : Cardinal.{w}} {D : Type v}
theorem solution {C : Coloring (Kappa κ) D} {δ β : Kappa κ} {hβ : β ≤ δ}
    {α : Kappa κ} {d : D} :
    (α, d) ∈ fiberRestr C δ β hβ ↔ ∃ h : α < β, d = C.color α δ (h.trans_le hβ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
