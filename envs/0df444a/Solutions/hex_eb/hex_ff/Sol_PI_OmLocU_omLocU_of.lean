-- Prove2me | solution 1 for PI.OmLocU.omLocU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:14.157967+00:00
-- url     : https://prove2.me/submissions/b84e2890-917c-4493-992c-45ed7594a7d4

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Theorems.hex_7b.hex_fc.Thm_PI_OmLocU_omAt_compl_zero
import Theorems.hex_38.hex_c7.Thm_PI_OmLocU_smul_mem_LamT
import Theorems.hex_1c.hex_f5.Thm_PI_OmLocU_qv_pos
import Theorems.hex_05.hex_a6.Thm_PI_OmLocU_absV_dV_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a)
    (hSd : (StdHyp σ J ψ → (∃ μ, SdW F E σ n J (Fv F v) (psiV F ψ v) a μ) ∧ ∃ ν, SdHerm F E σ (Fv F v) (psiV F ψ v) a ν))
    (hOm : OmUnique σ J ψ v a) (hU : UnifEx v)
    (h1 : OrbAll σ J ψ v Λ a Y) (h2 : FibU σ J ψ v Λ a Y) (h3 : CountU σ J ψ v Λ a Y)
    (h4 : SdVolW σ J ψ v Λ a) (h5 : SdVolH σ J ψ v a) :
    Formalism.L2.SG.Pf.NcLoc.OmLocU σ J ψ v Λ a Y := by
  intro hS hL hSD hUn ha hP hdet
  have hG : GoodY σ J ψ v Λ a Y := ⟨hS, hL, hSD, hUn, ha, hP, hdet⟩
  obtain ⟨ϖ, hϖ⟩ := hU
  obtain ⟨hW, hH⟩ := hSd hS
  set T := gramR (Fv F v) σ J Y with hTdef
  set ω := omAt σ J ψ v T with hω
  set O := {X | ∃ k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v, X = k • Y} with hO

  have hYL : Y ∈ LamT v Λ a := hP.1
  have hsub : O ⊆ LamT v Λ a := by
    rintro X ⟨k, hk, rfl⟩; exact smul_mem_LamT σ J v Λ k hk Y hYL
  have hsup : LamT v Λ a ⊆ O ∪ {X | gramR (Fv F v) σ J X = T}ᶜ := by
    intro X hX
    by_cases hg : gramR (Fv F v) σ J X = T
    · exact Or.inl (h1 hG X hX hg)
    · exact Or.inr hg
  have hEq : ω O = ω (LamT v Λ a) := by
    apply le_antisymm (measure_mono hsub)
    calc ω (LamT v Λ a) ≤ ω (O ∪ {X | gramR (Fv F v) σ J X = T}ᶜ) := measure_mono hsup
      _ ≤ ω O + ω {X | gramR (Fv F v) σ J X = T}ᶜ := measure_union_le _ _
      _ = ω O := by rw [omAt_compl_zero σ J ψ v T, add_zero]
  show ω O = _
  rw [hEq, hω, h2 hG (hOm hS).1 ϖ hϖ, h3 hG hW ϖ hϖ, h4 hS hL hSD hUn hW, h5 hS hUn hH ϖ hϖ]
  have hq := qv_pos v
  have hd := absV_dV_pos v
  rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hd.le _), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  have e : absV v (dV v) ^ ((n : ℝ) * a - (a : ℝ) ^ 2 / 2) =
      absV v (dV v) ^ ((n : ℝ) * a) / absV v (dV v) ^ ((a : ℝ) ^ 2 / 2) := Real.rpow_sub hd _ _
  rw [e]
  unfold prodEta
  have : (0 : ℝ) < qv v ^ (-((a : ℤ) ^ 2)) := zpow_pos hq _
  have : (0 : ℝ) < absV v (dV v) ^ ((a : ℝ) ^ 2 / 2) := Real.rpow_pos_of_pos hd _
  field_simp
end PI.OmLocU
