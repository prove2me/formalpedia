-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.jpAlt_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:54:46.917565+00:00
-- url     : https://prove2.me/submissions/4aebde2e-ca1d-400d-b7fc-cf201f57e5d6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
import Theorems.hex_b9.hex_6a.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_red
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_gam
import Theorems.hex_1a.hex_8b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_cpow_key
import Theorems.hex_5f.hex_5b.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_Wz_left
import Theorems.hex_c2.hex_9d.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_diff_cZ
import Theorems.hex_15.hex_3d.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_cZ_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open AltPf
namespace GlobalTheory.CompanionTheory.Jp
theorem _root_.solution : JpIw → JpHgt → JpUnif → JpCmp → JpPos → JpCondition := by
  intro hIw hHgt hUnif hCmp hPos
  intro O L _ _ _ _ _ _ _ n r t hrt hr ψ₀ hψ β hβ
  refine ⟨cZ ψ₀ β, diff_cZ ψ₀ β, cZ_ne hPos hrt ψ₀ hψ β hβ, ?_⟩
  intro ϖ hϖ w hw ℓ hℓ nv hnv h hh X _ _ _ ν _ _ ρ hρ hmeas z
  have hT : ∀ κ : GL (Ix n) O, ∃ hb, IsRed (O := O) w κ hb := by
    intro κ
    obtain ⟨a, d, b, κ', e⟩ := hIw O L n (inL κ * tauM w)
    exact ⟨resK κ', a, d, b, κ', e, rfl⟩
  choose T hTr using hT
  have hF : ∀ (κ : GL (Ix n) O) (Y : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField O)),
      (((h (inL κ * nU ((w⁻¹ : Lˣ).1 • liftM (L := L) ℓ Y)) : ℝ≥0) : ℝ) : ℂ) ^ (z + (n : ℂ) / 2) =
        (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^
          (((iD (T κ * nU Y) : ℂ) - iD (T κ)) * (2 * z + n)) := by
    intro κ Y
    rw [cpow_key Fintype.card_pos _ _ _ (z + (n : ℂ) / 2)
      (h_red hIw hHgt hϖ hw hnv hh hℓ κ (T κ) (hTr κ) Y)]
    congr 2
    ring
  have hW : ∀ κ : GL (Ix n) O, Wz ψ₀ β z (T κ) =
      ∑ Y : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField O), coY ψ₀ β Y *
        (((h (inL κ * nU ((w⁻¹ : Lˣ).1 • liftM (L := L) ℓ Y)) : ℝ≥0) : ℝ) : ℂ) ^ (z + (n : ℂ) / 2) := by
    intro κ
    unfold Wz
    exact Finset.sum_congr rfl (fun Y _ => by rw [hF])
  have hinv : ∀ κ : GL (Ix n) O, ∀ γ ∈ Gam2 (n := n) ϖ,
      Wz ψ₀ β z (T (κ * γ)) = Wz ψ₀ β z (T κ) := by
    intro κ γ hγ
    rw [hW, hW]
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    have := h_gam (L := L) hIw hw hh (Y.map ℓ) κ γ hγ
    unfold liftM
    rw [this]
  have hint : (fun x : X => ∑ Y : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField O), coY ψ₀ β Y *
      (((h (inL (ρ x) * nU ((w⁻¹ : Lˣ).1 • liftM (L := L) ℓ Y)) : ℝ≥0) : ℝ) : ℂ) ^ (z + (n : ℂ) / 2)) =
      fun x => (fun κ => Wz ψ₀ β z (T κ)) (ρ x) := by
    funext x
    exact (hW (ρ x)).symm
  have h1 := hUnif O n ϖ hϖ X ν ρ hρ hmeas (fun κ => Wz ψ₀ β z (T κ)) hinv
  have h2 := hCmp O L n ϖ hϖ w hw (Wz ψ₀ β z) (Wz_left ψ₀ β z) T hTr
  rw [hint]
  exact h1.trans h2
end GlobalTheory.CompanionTheory.Jp
