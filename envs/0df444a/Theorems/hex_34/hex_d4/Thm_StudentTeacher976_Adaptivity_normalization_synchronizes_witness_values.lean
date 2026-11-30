-- Prove2me | Theorems.hex_34.hex_d4.Thm_StudentTeacher976_Adaptivity_normalization_synchronizes_witness_values
-- name    : StudentTeacher976.Adaptivity.normalization_synchronizes_witness_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:09:43.855524+00:00
-- url     : https://prove2.me/theorems/34d452a3-ec69-5a4a-ab75-9f10bed6e393
-- title:
--   Normalized rows share the same valid witness word
-- statement:
--   Let $W$ be an exact-length witness presentation, $f$ a tuple student, and fix an input tuple $X$, a round $t$, and preceding reply batches $H$. Assume every current raw candidate row has exactly $|X|$ coordinates. If $Y,Z$ are in the normalized current batch and $j<|X|$, then
--
--   $$\operatorname{ValidWitness}_W(X_j,Y_j)\quad\Longrightarrow\quad Y_j=Z_j.$$
--
--   Thus whenever one normalized row has a valid witness at a coordinate, every normalized row carries that same word at that coordinate. This strengthens agreement of validity coverage to equality of the supplied witnesses themselves. It follows from the source's first-valid common-pool normalization, without a uniformity, winning, teacher, hardness or legal-history assumption.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 first paragraph on retaining supplied valid witnesses and following paragraph on combining valid information across simultaneous guesses. Exact common first-valid-witness consequence of the published normalization definition.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalization_synchronizes_witness_values {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ Y∈f X t H,Y.length=X.length)
    (j : ℕ) (hj : j<X.length) (Y Z : List Word)
    (hY : Y∈normalize W f X t H) (hZ : Z∈normalize W f X t H)
    (hv : ValidWitness W (X.getD j []) (Y.getD j [])) : Y.getD j []=Z.getD j [] := by sorry
