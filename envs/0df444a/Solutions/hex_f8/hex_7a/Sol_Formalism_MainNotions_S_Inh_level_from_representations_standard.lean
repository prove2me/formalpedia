-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.level_from_representations_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:33.395553+00:00
-- url     : https://prove2.me/submissions/3903f09b-f5ed-4239-ad43-0d252fbf60f4

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_4d.hex_fb.Thm_Formalism_MainNotions_S_Inh_hermitian_norm_negative_vector_eq_one
import Theorems.hex_e1.hex_4b.Thm_Formalism_MainNotions_S_Inh_negative_basis_vector_mem_Wb
import Theorems.hex_a5.hex_cd.Thm_Formalism_MainNotions_S_Inh_big_cell_section_negative_vector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution : (levelFromCompactRepresentations k0 r Hp Hq σ σ').Std :=
  ⟨negative_basis_vector_mem_Wb k0 r, negative_basis_vector_mem_Wb k0 r, by show 0 < Tz (k0 + 1) r (negativeBasisVector k0 r); rw [hermitian_norm_negative_vector_eq_one]; norm_num,
    by show 0 < Tz (k0 + 1) r (negativeBasisVector k0 r); rw [hermitian_norm_negative_vector_eq_one]; norm_num, big_cell_section_negative_vector k0 r⟩
end Formalism.MainNotions.S.Inh
