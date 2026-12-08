-- Prove2me | solution 4 for Neutral.B1.equivariant_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:34:18.783329+00:00
-- url     : https://prove2.me/submissions/e203f824-24f0-451b-82a7-c4f9dea7a6d5

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Representation
open Neutral Neutral.B1
theorem solution {R Γ M : Type*} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M]
    (rho : Representation R Γ M) (c : R) :
    ∀ g m, (c • LinearMap.id : M →ₗ[R] M) (rho g m) = rho g ((c • LinearMap.id : M →ₗ[R] M) m) := by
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
