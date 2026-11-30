-- Prove2me | Theorems.hex_43.hex_1b.Thm_GlobalTheory_ClassFin_isNilpotent_of_forall_algHom_eq_zero
-- name    : GlobalTheory.ClassFin.isNilpotent_of_forall_algHom_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:51.025805+00:00
-- url     : https://prove2.me/theorems/431b8ee1-898a-4580-aba3-c464706b131a
-- title:
--   Class Fin: is Nilpotent of forall alg Hom eq zero
-- statement:
--   The Class Fin construction uses the is Nilpotent of forall alg Hom eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNilpotentTmulSubTmulOfConstOnFibres.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNilpotentTmulSubTmulOfConstOnFibres.lean#L8-L26

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_4f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.isNilpotent_of_forall_algHom_eq_zero (T : Type) [CommRing T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] (x : T) (h : ∀ ω : T →ₐ[ℂ] ℂ, ω x = 0) : IsNilpotent x := by sorry
