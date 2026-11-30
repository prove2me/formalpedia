-- Prove2me | solution 1 for suffices_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:50:41.744487+00:00
-- url     : https://prove2.me/submissions/9278cdb7-b40c-4ff2-9fbc-966dce94f503

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_9d.hex_ae.Def_Polychromatic_FourThree_Theory
import Theorems.hex_3a.hex_0a.Thm_canonical_min_zero
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_1e.hex_b0.Thm_polychromNumber_pair
import Theorems.hex_91.hex_5e.Thm_polychromNumber_singleton
import Theorems.hex_ac.hex_59.Thm_polychromNumber_univ
attribute [local simp] hasPolychromColouring_neg
attribute [local simp] hasPolychromColouring_univ
attribute [local simp] polychromNumber_pair
attribute [local simp] polychromNumber_singleton
attribute [local simp] polychromNumber_univ



set_option autoImplicit true
open Finset
theorem _root_.solution
    (h : ∀ S : Finset ℤ, #S = 4 → Minimal (· ∈ S) 0 → HasPolychromColouring (Fin 3) S):
    ∀ S : Finset ℤ, #S = 4 → HasPolychromColouring (Fin 3) S :=
  canonical_min_zero (by simp) h
