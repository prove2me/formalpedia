-- Prove2me | solution 1 for GlobalTheory.UnramifiedHomBound.unramified_homs_bounded_by_class_number_of_artin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:53:19.679267+00:00
-- url     : https://prove2.me/submissions/61f6e2f9-07b5-4c19-b203-af171b612b31

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRecStatement
import Definitions.hex_a5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtin
import Theorems.hex_12.hex_95.Thm_GlobalTheory_UnramifiedHomBound_l_ne_zero
import Theorems.hex_51.hex_56.Thm_GlobalTheory_UnramifiedHomBound_length_unrHom_le
import Theorems.hex_3d.hex_51.Thm_GlobalTheory_T_unramifiedGaloisHoms_bounded_classNumber_of_artinReciprocity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.UnramifiedHomBound
namespace GlobalTheory.UnramifiedHomBound
theorem _root_.solution :
    GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.UnramifiedClassFieldBound i := by
  intro hA D i
  have h := length_unrHom_le (GlobalTheory.T.unramifiedGaloisHoms_bounded_classNumber_of_artinReciprocity hA) D i
  have hfin : Module.length (D.nd.O i) (D.nd.O i ⧸ Ideal.span {((D.nd.l i : ℕ) : D.nd.O i)}) ≠ ⊤ :=
    Module.length_ne_top_iff.2
      (isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero (l_ne_zero D i)))
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 hfin
  have hlt : Module.length (D.nd.O i) ↥(TruncatedSeriesCountingIdentities.unrHom i) < ⊤ := by
    refine lt_of_le_of_lt h ?_
    rw [← he, ← Nat.cast_mul]
    exact ENat.natCast_lt_top _
  refine ⟨hlt, ?_⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hlt.ne
  rw [← he, ← hn, ← Nat.cast_mul, Nat.cast_le] at h
  unfold lenUnit
  rw [← he, ← hn, ENat.toNat_natCast, ENat.toNat_natCast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
  rw [mul_comm]
  exact_mod_cast h
end GlobalTheory.UnramifiedHomBound
