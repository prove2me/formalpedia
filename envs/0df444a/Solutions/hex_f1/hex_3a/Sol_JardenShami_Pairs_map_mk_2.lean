-- Prove2me | solution 2 for JardenShami.Pairs.map_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:30:32.873463+00:00
-- url     : https://prove2.me/submissions/daf4c2ec-bd67-438e-a0ec-bde11fd2d53f

import Definitions.hex_01.hex_dc.Def_MyResearchesLLMLean_JardenShami_Section2
import Definitions.hex_a3.hex_63.Def_MyResearchesLLMLean_JardenShami_Section3
set_option autoImplicit true
open Cardinal
universe v w
noncomputable section
open JardenShami
theorem solution {A B : Type*} (f : A → B) (hf : Function.Injective f) (a b : A)
    (h : a ≠ b) : Pairs.map f hf (Pairs.mk a b h) = Pairs.mk (f a) (f b) (hf.ne h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
