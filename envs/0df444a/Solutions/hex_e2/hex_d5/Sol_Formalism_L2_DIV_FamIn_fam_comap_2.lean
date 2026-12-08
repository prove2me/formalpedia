-- Prove2me | solution 2 for Formalism.L2.DIV.FamIn.fam_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:45:12.603306+00:00
-- url     : https://prove2.me/submissions/ccc49a10-d311-4eda-954e-130503ef128f

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
open Formalism.L2.DIV.FamIn
variable {T T' : Type} {m : ℕ} (A : FamIn K G Pl0 T m)
theorem solution (f : T' → T) (μ0' : T') : (A.comap f μ0').fam = A.fam.comap f μ0' := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold A.comap; try unfold fam; try unfold A.fam.comap; first | rfl | ring | abel | norm_num | simp_all | grind)
