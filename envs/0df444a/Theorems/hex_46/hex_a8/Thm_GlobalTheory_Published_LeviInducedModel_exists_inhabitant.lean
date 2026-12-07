-- Prove2me | Theorems.hex_46.hex_a8.Thm_GlobalTheory_Published_LeviInducedModel_exists_inhabitant
-- name    : GlobalTheory.Published.LeviInducedModel.exists_inhabitant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:58:56.780146+00:00
-- url     : https://prove2.me/theorems/46a84f2b-5d57-5bd1-a99a-849cef6fcb6e
-- title:
--   Levi Induced Model: exists inhabitant
-- statement:
--   The Levi Induced Model construction uses the exists inhabitant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DetALeviTorus.lean#L62-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/DetALeviTorus.lean#L62-L148

import Mathlib
import Definitions.hex_7c.hex_cd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviCentreInducedUnitary_f8fe54213d4a79ad
import Definitions.hex_24.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsInhabitant_47cb655a117960e3
import Definitions.hex_d8.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DetALeviTorus_8fac101de53ce0a1
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_89.hex_27.Thm_GlobalTheory_Published_LeviCentreModel_exists_inhabitant
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Published.LeviCentreModel
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LeviInducedModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.Published.LeviInducedModel.exists_inhabitant (hσ : IsCMExt F E σ) :
    ∃ (Y : Spc F E 3) (Y₁ : Spc F E 1) (H : Plane E 3 1) (ψ : UA σ Y.J → ℂ) (χ : Chr F E) (c : E)
      (φ : GAd σ (c • Y.J.map σ) → ℂ) (V : Submodule ℂ (GAd σ (c • Y₁.J.map σ) → ℂ)) (Kc : Set (UA σ Y.J)),
      (∀ i j, σ (Y.J j i) = -Y.J i j) ∧ form σ Y.J H.x H.x = 0 ∧ form σ Y.J H.y H.y = 0 ∧ form σ Y.J H.x H.y = 1 ∧
      (∀ u, form σ Y.J (H.ι *ᵥ u) H.x = 0 ∧ form σ Y.J (H.ι *ᵥ u) H.y = 0) ∧ H.ιᵀ * Y.J * H.ι.map σ = Y₁.J ∧
      (∀ u ∈ unip σ Y H, ∀ x, ψ (u * x) = ψ x) ∧ Continuous (fun t : (AE F E)ˣ => (χ t : ℂ)) ∧
      (∀ t m, IsLevi (W₁ := Y₁) H t 1 m → ∀ x, ψ (m * x) = (χ t : ℂ) * ψ x) ∧
      c ≠ 0 ∧ IsHermND σ (c • Y.J.map σ) ∧ IsHermND σ (c • Y₁.J.map σ) ∧
      (∀ (g : UA σ Y.J) (g' : GAd σ (c • Y.J.map σ)), g.1 = g'.1 → φ g' = ψ g) ∧ GlobalTheory.UAut.IsSm σ (c • Y.J.map σ) φ ∧
      FiniteDimensional ℂ V ∧ (∀ v ∈ V, GlobalTheory.UAut.IsSm σ (c • Y₁.J.map σ) v) ∧
      (∀ v ∈ V, ∀ z, GlobalTheory.UAut.IsCentral σ (c • Y₁.J.map σ) z → GlobalTheory.UAut.dop z v ∈ V) ∧
      (∀ x : UA σ Y.J, ∃ u ∈ unip σ Y H, ∃ t h₁ m, IsLevi (W₁ := Y₁) H t h₁ m ∧ ∃ k ∈ Kc, x = u * m * k) ∧
      (∀ k ∈ Kc, ∃ v ∈ V, ∀ (h₁ : UA σ Y₁.J) (m : UA σ Y.J) (g' : GAd σ (c • Y₁.J.map σ)),
        IsLevi (W₁ := Y₁) H 1 h₁ m → h₁.1 = g'.1 → v g' = ψ (m * k)) ∧
      ψ 1 = 1 ∧ (∃ t, χ t ≠ 1) ∧ (∃ v ∈ V, ∃ a, v a ≠ v 1) ∧
      FiniteDimensional ℂ (Submodule.span ℂ {u | ∃ z, GlobalTheory.UAut.IsCentral σ (c • Y.J.map σ) z ∧ u = GlobalTheory.UAut.dop z φ}) := by sorry
