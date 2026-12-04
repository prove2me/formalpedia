-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.SerreVan.serre_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:18:13.771648+00:00
-- url     : https://prove2.me/submissions/3dad58b5-d562-43b8-bb7e-97e14cb28b11

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
import Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous
import Theorems.hex_2f.hex_bb.Thm_GlobalTheory_CompanionTheory_GE_SerreVan_charts
import Theorems.hex_5f.hex_9e.Thm_UpperTheory_Reformulated_B_ProjectiveCharts_charts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.SerreVan
variable {B : Type} [CommRing B] {M : ℕ}
variable {P Q : Ideal (MvPolynomial (Fin M) B)}
namespace GlobalTheory.CompanionTheory.GE.SerreVan
theorem _root_.solution : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (N : ℕ)
    (P : Ideal (MvPolynomial (Fin (N + 1)) B)), HomogIdeal P →
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (k : ℕ) (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) B),
      (∀ i, (f i).IsHomogeneous (n + k)) →
      (∀ i j, ∃ m : ℕ, (X i * X j) ^ m * (X j ^ k * f i - X i ^ k * f j) ∈ P) →
      ∃ g : MvPolynomial (Fin (N + 1)) B, g.IsHomogeneous n ∧
        ∀ i, ∃ m : ℕ, X i ^ m * (X i ^ k * g - f i) ∈ P := by
  intro B _ _ N P hP
  obtain ⟨n₀, -, h⟩ := charts (B := B) (M := N + 1) Finset.univ ⊤ P (fun _ _ _ => trivial) hP
    le_top (fun j hj => absurd (Finset.mem_univ j) hj)
  refine ⟨n₀, fun n hn k f hf hc => ?_⟩
  obtain ⟨g, -, hgh, hg⟩ := h n hn k f (fun i _ => ⟨trivial, hf i⟩)
    (fun i _ j _ => hc i j)
  exact ⟨g, hgh, fun i => hg i (Finset.mem_univ i)⟩
end GlobalTheory.CompanionTheory.GE.SerreVan
