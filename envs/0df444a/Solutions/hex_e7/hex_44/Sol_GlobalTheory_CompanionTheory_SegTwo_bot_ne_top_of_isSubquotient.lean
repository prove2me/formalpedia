-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegTwo.bot_ne_top_of_isSubquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:14.673971+00:00
-- url     : https://prove2.me/submissions/5a137a36-5eaa-4618-a360-79da4d918217

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff
import Definitions.hex_1e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoIrreducibleSub
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0b.hex_49.Thm_GlobalTheory_BI_nontrivial_of_isIrreducible
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SegTwo
theorem _root_.solution {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N) {V Y : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y] {P : Representation ℂ (GL (Fin N) k) V}
    {τ : Representation ℂ (Levi k fun a => Fin (d a)) Y} (hτ : τ.IsIrreducible)
    (h : IsSubquotient τ (jac e P)) : (⊥ : Subrepresentation P) ≠ ⊤ := by
  intro hb
  obtain ⟨T, f, hf⟩ := h
  haveI := Model.nontrivial_of_isIrreducible hτ
  obtain ⟨w, hw⟩ := exists_ne (0 : Y)
  obtain ⟨t, rfl⟩ := hf w
  have hV : ∀ v : V, v = 0 := fun v => by
    have h1 : v ∈ (⊤ : Subrepresentation P).toSubmodule := trivial
    rw [← hb] at h1
    exact h1
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ t.1
  have h0 : t = 0 := Subtype.ext (by rw [← hu, hV u]; rfl)
  exact hw (by rw [h0, map_zero])
end GlobalTheory.CompanionTheory.SegTwo
