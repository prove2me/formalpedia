-- Prove2me | solution 1 for GlobalTheory.EisLineModel.eisensteinIsotropicLine_of_isWittFrame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:05:48.208327+00:00
-- url     : https://prove2.me/submissions/98a974b5-b5d1-4142-9f1f-2dbe35585d47

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_7d.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsModerateFormAdd_0a888950bd7c33e7
import Theorems.hex_62.hex_0c.Thm_GlobalTheory_EisLine_isModerateForm_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisLine
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.EisLineModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution (hP : GlobalTheory.Published.EisensteinIsotropicLine) (hc : IsCMExt F E σ) (hu : Algebra.Unramified (𝓞 F) (𝓞 E))
    (hJ : IsHermND σ J) {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} (hW : IsWittFrame σ J X Y)
    {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)} (hA : IsAdapted σ J X Y L a) {h : GAd σ J → ℝ}
    (h1 : ∀ g, ∃ p, ∃ l : (AF F ⊗[F] E)ˣ, (matHom _ σ J p).1 * adMat F (X.submatrix id fun _ : Fin 1 => 0) =
      l.1 • adMat F (X.submatrix id fun _ : Fin 1 => 0) ∧ ∃ k ∈ levelAll σ J L a, g = p * k)
    (h2 : ∀ p, ∀ l : (AF F ⊗[F] E)ˣ, (matHom _ σ J p).1 * adMat F (X.submatrix id fun _ : Fin 1 => 0) =
      l.1 • adMat F (X.submatrix id fun _ : Fin 1 => 0) → ∀ k ∈ levelAll σ J L a, h (p * k) = absE F E l) :
    ∃ (Eis : ℂ → GAd σ J → ℂ) (c : ℂ → ℂ), MeromorphicOn c Set.univ ∧ (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, c s ≠ 0) ∧
      ∀ g s₀, MeromorphicAt (fun s => Eis s g) s₀ := by
  obtain ⟨Eis, c, -, -, h3, h4, h5⟩ := hP F E σ hc hu n J hJ r X Y hW _ _ rfl rfl L a hA h h1 h2
  refine ⟨Eis, c, h3, fun s₀ => (h5 s₀).mono fun s hs => left_ne_zero_of_mul_eq_one hs.1, fun g s₀ => ?_⟩
  obtain ⟨k, U, H, hU, e, -, hd⟩ := h4 s₀
  have a1 : AnalyticAt ℂ (fun s => H s g) s₀ := (hd _ (isModerateForm_proj σ J g)).analyticAt hU
  have a2 : MeromorphicAt (fun s => H s g / (s - s₀) ^ k) s₀ :=
    a1.meromorphicAt.fun_div (by fun_prop)
  refine a2.congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with s hs hs'
  rw [e s hs hs' g, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 hs'))]
