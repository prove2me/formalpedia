-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.colW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:11.776945+00:00
-- url     : https://prove2.me/submissions/1badea6f-7ca1-46a4-bd2e-dd896f29d7d6

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_f8.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_twist_prod
import Theorems.hex_07.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_step_col
import Theorems.hex_df.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_ColFac_line
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_detFac_eq
import Theorems.hex_40.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_zW_ne
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_xv_line
import Theorems.hex_03.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_detW
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] {x₀ : (Σ k, J₀ k) → Ω} {m : Ψ ⊕ Ψ → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution {R : Subring Ω} {F : FrameD n J₀ Ω p q} (hF : FrameIds A x₀ m F) (hR : BaseGood A x₀ R F) (τ : Ψ)
    (hp : 0 < p) : ColFac R (A (.inl τ) * (F.T τ).submatrix (posOf p q (.inl τ)) (posOf p q (.inl τ)))
      (chartX x₀ F ^ m (.inl τ)) := by
  rcases Nat.lt_or_ge 1 p with h2 | h1
  · let r : Ψ × Fin (p + q) := (τ, ⟨0, by omega⟩)
    have hpr : IsProperStep (p + q) p r.2 := ⟨by show 0 + 1 ≠ p; omega, by show 0 + 1 ≠ p + q; omega⟩
    have hst : stepOf Ψ p q r = ⟨.inl τ, ⟨0, hp⟩⟩ := dif_pos hp
    have h := step_col A x₀ m R F hF hR r (.inl τ) ⟨0, hp⟩ rfl hst hpr
    have hw : wtOf m r = m (.inl τ) := by
      have a1 : rkW r.2 = 1 := by show min (0 + 1) p = 1; omega
      have a2 : rkO r.2 = 0 := by show 0 + 1 - min (0 + 1) p = 0; omega
      unfold wtOf
      rw [a1, a2, zero_mul, add_zero, one_mul]
    have e1 : ¬ p ≤ (r.2 : ℕ) + 1 := by show ¬ p ≤ 0 + 1; omega
    have e2 : ¬ (r.2 : ℕ) + 1 = p + q := by show ¬ 0 + 1 = p + q; omega
    rw [twist_prod, detFac_eq, if_neg e1, if_neg e2, dif_neg (fun e => e1 e.2), dif_neg (fun e => e2 e.2), hw] at h
    simp only [mul_one, one_smul] at h
    exact h
  · have hp1 : p = 1 := by omega
    obtain ⟨v, h0, hvR, hvi, e⟩ := detW hF hR τ (m := m)
    let t : StepIx Ψ p q := ⟨.inl τ, ⟨p - 1, by show p - 1 < p; omega⟩⟩
    have ht : (t.2 : ℕ) = 0 := by show p - 1 = 0; omega
    let a : Fin ((t.2 : ℕ) + 1) := ⟨0, by omega⟩
    let J : Fin ((t.2 : ℕ) + 1) → Fin (n (.inl τ)) := F.c (fullW τ hp)
    have hz : ∀ i : Fin ((t.2 : ℕ) + 1) → Fin (n (.inl τ)),
        xb A x₀ ⟨fullW τ hp, i⟩ = A (.inl τ) (i a) ⟨0, hp⟩ := fun i => xv_line t ht i a
    refine ColFac.line hp1 (A (.inl τ)) _ ⟨0, hp⟩ (J a) ?_ ?_ h0 hvR hvi ?_
    · exact fun e0 => zW_ne hR τ hp ((hz J).trans e0)
    · intro j
      have := (hR.1 (fullW τ hp)).2 (fun _ => j)
      rwa [hz (fun _ => j), show xb A x₀ ⟨fullW τ hp, F.c (fullW τ hp)⟩ = A (.inl τ) (J a) ⟨0, hp⟩ from hz J] at this
    · have hd : (wBlock (F.T τ)).det = wBlock (F.T τ) ⟨0, hp⟩ ⟨0, hp⟩ :=
        Matrix.det_eq_elem_of_card_eq_one (by simp [hp1]) _
      have hzz : A (.inl τ) (J a) ⟨0, hp⟩ = zW A x₀ F τ hp := (hz J).symm
      show wBlock (F.T τ) ⟨0, hp⟩ ⟨0, hp⟩ * A (.inl τ) (J a) ⟨0, hp⟩ = _
      have hpw : chartX x₀ F ^ (p * m (.inl τ)) = chartX x₀ F ^ m (.inl τ) := by
        congr 1
        rw [hp1, one_mul]
      rw [← hd, e, hzz, show aW A x₀ F τ = (zW A x₀ F τ hp)⁻¹ from dif_pos hp, hpw]
      have := zW_ne hR τ hp
      field_simp
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
