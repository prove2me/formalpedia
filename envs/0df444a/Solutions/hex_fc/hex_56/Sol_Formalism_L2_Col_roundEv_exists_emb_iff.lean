-- Prove2me | solution 1 for Formalism.L2.Col.roundEv_exists_emb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:26.389606+00:00
-- url     : https://prove2.me/submissions/1e3cb6f6-e9da-4a9f-8617-f91090fa6ce5

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Theorems.hex_8e.hex_7d.Thm_Formalism_L2_Col_GSD_Ev_exists_emb_iff
import Theorems.hex_16.hex_16.Thm_Formalism_L2_Col_exists_VV_of_mem_RatSpanG
import Theorems.hex_57.hex_f8.Thm_Formalism_L2_Col_map_mem_RatSpanG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
    (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
    (h : (formGSD (roundPk X lam L) Λ).Ok) (φ : (formGSD (roundPk X lam L) Λ).Cl → FrS X σ₀ n → ℂ) :
    (∃ x, (roundEv σ₀ hσ lam L Λ).emb x = φ) ↔
      φ ∈ (roundEv σ₀ hσ lam L Λ).Fi ∧ ∀ c, ∃ P ∈ RatSpanG σ₀ lam, φ c = fnOf _ (shiftOf lam) 1 P := by
  rw [(roundEv σ₀ hσ lam L Λ).exists_emb_iff h φ]
  refine and_congr_right fun _ => forall_congr' fun c => ?_
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, map_mem_RatSpanG σ₀ lam (v : VV X.K lam).2, hv⟩
  · rintro ⟨P, hP, hv⟩
    obtain ⟨F, hF, rfl⟩ := exists_VV_of_mem_RatSpanG σ₀ lam hP
    exact ⟨(⟨F, hF⟩ : VV X.K lam), hv⟩
end Formalism.L2.Col
