-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegAdelicProof.exists_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:29:11.566211+00:00
-- url     : https://prove2.me/submissions/126c4274-7ce4-4e4b-aa9a-f559620f2dfe

import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

theorem aux_li {K : Type} [Field K] {n k : ℕ} (M : Matrix (Fin n) (Fin k) K)
    (h : LinearIndependent K Mᵀ) : ∃ L : Matrix (Fin k) (Fin n) K, L * M = 1 := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    have : Function.Injective M.mulVec := Matrix.mulVec_injective_iff.mpr h
    exact this
  obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
theorem _root_.solution {K : Type} [Field K] {n k : ℕ} (M : Matrix (Fin n) (Fin k) K)
    (h : LinearIndependent K Mᵀ) : ∃ L : Matrix (Fin k) (Fin n) K, L * M = 1  := by
  exact aux_li M h

