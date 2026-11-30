-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_proof_e9637f9c9352
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:22.933518+00:00
-- url     : https://prove2.me/submissions/c41da56f-5451-4015-a2fb-10b1df6eec60

import Mathlib
import Definitions.hex_6e.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StatementsMeanLogPlus
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
import Theorems.hex_cc.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_cmType_one_le_norm_315d3fecf239
import Theorems.hex_5d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_exists_common_denom_7e7f97a679ca
import Theorems.hex_b6.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_isUnit_det_of_eq_signMat_a9e5680f0adc
import Theorems.hex_cb.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FirstMinPos_norm_sq_le_of_isUnit_3755204b0db0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
namespace GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
theorem _root_.solution (D : FullerData II Ψ K ι Ω E Em) : FirstMinPos.Statement D := by
  intro z hz
  classical
  obtain ⟨d, hd0, hd⟩ := exists_common_denom D.herm
  have hP : ∀ τ, IsUnit (D.per z τ).det := fun τ => isUnit_det_of_eq_signMat (D.per_witt z hz τ)
  have hdR : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    positivity
  set g : Ψ → ℝ := fun τ => 2 * ‖D.herm.emb τ D.herm.ξ‖ /
    ((d : ℝ) ^ 2 * (∑ b, ∑ a, ‖D.per z τ b a‖ ^ 2 + 1)) with hg
  have hgpos : ∀ τ, 0 < g τ := by
    intro τ
    have : D.herm.emb τ D.herm.ξ ≠ 0 := (map_ne_zero _).mpr D.herm.ξ_ne
    have : 0 < ‖D.herm.emb τ D.herm.ξ‖ := norm_pos_iff.mpr this
    positivity
  have hbound : ∀ v ∈ D.herm.L, v ≠ 0 → ∃ τ, g τ ≤ D.hodgeNormSq z v := by
    intro v hv hv0
    obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
      by_contra! h
      exact hv0 (funext h)
    obtain ⟨τ, hτ⟩ := exists_cmType_one_le_norm D.herm (hd v hv b) (smul_ne_zero hd0 hb)
    refine ⟨τ, ?_⟩
    set w : Fin D.N → ℂ := fun b => D.herm.emb τ (v b) with hwdef
    have hw : 1 ≤ (d : ℝ) ^ 2 * ‖w b‖ ^ 2 := by
      have he : ‖D.herm.emb τ (d • v b)‖ = |(d : ℝ)| * ‖w b‖ := by
        simp [w, zsmul_eq_mul]
      rw [he] at hτ
      have := pow_le_pow_left₀ zero_le_one hτ 2
      rw [mul_pow, sq_abs, one_pow] at this
      exact this
    set Kτ : ℝ := ∑ b, ∑ a, ‖D.per z τ b a‖ ^ 2 + 1 with hK
    have hrow : ∑ a, ‖D.per z τ b a‖ ^ 2 ≤ Kτ := by
      have h := Finset.single_le_sum (s := Finset.univ) (f := fun b' => ∑ a, ‖D.per z τ b' a‖ ^ 2)
        (fun b' _ => Finset.sum_nonneg fun a _ => sq_nonneg ‖D.per z τ b' a‖) (Finset.mem_univ b)
      exact le_add_of_le_of_nonneg h zero_le_one
    set s : ℝ := ∑ a, ‖((D.per z τ)⁻¹ *ᵥ w) a‖ ^ 2 with hs
    have hs0 : 0 ≤ s := by positivity
    have hc := norm_sq_le_of_isUnit (hP τ) w b
    have h1 : 1 ≤ (d : ℝ) ^ 2 * Kτ * s := by
      calc (1 : ℝ) ≤ (d : ℝ) ^ 2 * ‖w b‖ ^ 2 := hw
        _ ≤ (d : ℝ) ^ 2 * ((∑ a, ‖D.per z τ b a‖ ^ 2) * s) := by gcongr
        _ ≤ (d : ℝ) ^ 2 * (Kτ * s) := by gcongr
        _ = (d : ℝ) ^ 2 * Kτ * s := by ring
    have hterm : 2 * ‖D.herm.emb τ D.herm.ξ‖ * s ≤ D.hodgeNormSq z v := by
      unfold FullerData.hodgeNormSq
      exact Finset.single_le_sum (f := fun τ' => 2 * ‖D.herm.emb τ' D.herm.ξ‖ *
          ∑ a, ‖((D.per z τ')⁻¹ *ᵥ fun b => D.herm.emb τ' (v b)) a‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ τ)
    have hKτ : 0 < Kτ := by
      have : 0 ≤ ∑ b', ∑ a, ‖D.per z τ b' a‖ ^ 2 :=
        Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun a _ => sq_nonneg ‖D.per z τ b' a‖
      linarith
    have hKpos : 0 < (d : ℝ) ^ 2 * Kτ := mul_pos hdR hKτ
    have hc0 : 0 ≤ 2 * ‖D.herm.emb τ D.herm.ξ‖ := mul_nonneg zero_le_two (norm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 hc0
    calc g τ = 2 * ‖D.herm.emb τ D.herm.ξ‖ / ((d : ℝ) ^ 2 * Kτ) := rfl
      _ ≤ 2 * ‖D.herm.emb τ D.herm.ξ‖ * s := by
        rw [div_le_iff₀ hKpos]
        nlinarith
      _ ≤ _ := hterm
  obtain ⟨v0, hv0L, hv0⟩ : ∃ v ∈ D.herm.L, v ≠ 0 := by
    by_contra! h
    have h2 : 2 ≤ D.N := D.two_le_N
    have : Nonempty (Fin D.N) := ⟨⟨0, by omega⟩⟩
    have hbot : Submodule.span ℚ (D.herm.L : Set (Fin D.N → Em)) = ⊥ :=
      Submodule.span_eq_bot.mpr fun x hx => h x hx
    rw [D.herm.span] at hbot
    exact top_ne_bot hbot
  obtain ⟨τ0, -⟩ := hbound v0 hv0L hv0
  set δ : ℝ := Finset.univ.inf' ⟨τ0, Finset.mem_univ τ0⟩ g with hδ
  have hδpos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun τ _ => hgpos τ
  have hlow : Real.sqrt δ ≤ D.lam1 z := by
    unfold FullerData.lam1
    refine le_csInf ⟨_, v0, hv0L, hv0, rfl⟩ ?_
    rintro x ⟨v, hv, hvne, rfl⟩
    obtain ⟨τ, hτ⟩ := hbound v hv hvne
    exact Real.sqrt_le_sqrt ((Finset.inf'_le _ (Finset.mem_univ τ)).trans hτ)
  exact (Real.sqrt_pos.mpr hδpos).trans_le hlow
end GroundTheory.Heights₂.Heights.NineStatements.FirstMinPos
