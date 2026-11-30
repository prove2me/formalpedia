-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.aExt_mul_tMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:01.911096+00:00
-- url     : https://prove2.me/submissions/73989291-85c1-41c3-bbc3-f45cbeafc022

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_b7.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProduct
import Theorems.hex_ea.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_aExt_posOf
import Theorems.hex_df.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_aExt_off
import Theorems.hex_57.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_tMat_posOf
import Theorems.hex_d8.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_tMat_off
import Theorems.hex_6d.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_sum_aExt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution (A C : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
    (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (x : Ω) (m : Ψ ⊕ Ψ → ℕ)
    (hAT : ∀ s, A s * Ts s = (x ^ m s) • C s) (τ : Ψ) (s : Ψ ⊕ Ψ) (hs : s = .inl τ ∨ s = .inr τ) :
    aExt A s * tMat Ts τ = (x ^ m s) • aExt C s := by
  ext j b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 := BlockEmbeddings.sum_aExt_mul A (RingHom.id Ω) s j (fun a => tMat Ts τ a b)
  simp only [RingHom.id_apply] at h1
  rw [h1]
  by_cases hb : ∃ l', posOf p q s l' = b
  · obtain ⟨l', rfl⟩ := hb
    have h2 := congrFun (congrFun (hAT s) j) l'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h2
    rw [aExt_posOf, ← h2]
    exact Finset.sum_congr rfl fun l _ => by rw [tMat_posOf Ts τ s hs]
  · rw [aExt_off C s j b hb, mul_zero]
    exact Finset.sum_eq_zero fun l _ => by rw [tMat_off Ts τ s hs l b hb, mul_zero]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
