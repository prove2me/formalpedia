-- Prove2me | solution 1 for GlobalTheory.EllHermGlobal.eq_zero_of_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:18.026199+00:00
-- url     : https://prove2.me/submissions/5559596e-21c6-4a39-a394-4a8a8e6027b7

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCharpolySelfReciprocal
import Definitions.hex_ab.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTraceMulOfSeparableGenerated
import Definitions.hex_04.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianFormCharPoly
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EllHermGlobal
variable {E : Type} [Field E]
namespace GlobalTheory.EllHermGlobal
theorem _root_.solution {P : E[X]} (hs : Squarefree P) (y : AdjoinRoot P) (hy : IsNilpotent y) : y = 0 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨m, hm⟩ := hy
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [pow_zero] at hm
    have h1 : (AdjoinRoot.mk P 1) = 0 := AdjoinRoot.mk_eq_zero.2 hm
    rw [map_one] at h1
    rw [← mul_one (AdjoinRoot.mk P f), h1, mul_zero]
  · exact AdjoinRoot.mk_eq_zero.2 ((hs.dvd_pow_iff_dvd h.ne').1 hm)
end GlobalTheory.EllHermGlobal
