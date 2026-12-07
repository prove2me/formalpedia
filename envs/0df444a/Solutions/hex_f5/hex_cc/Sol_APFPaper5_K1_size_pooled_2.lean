-- Prove2me | solution 2 for APFPaper5.K1.size_pooled
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:50.014216+00:00
-- url     : https://prove2.me/submissions/f8fbefbf-13ec-4923-9271-2bb76df91207


set_option autoImplicit false

universe u
theorem solution {Run : Type u} (A B : List Run) : (A ++ B).length = A.length + B.length := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
