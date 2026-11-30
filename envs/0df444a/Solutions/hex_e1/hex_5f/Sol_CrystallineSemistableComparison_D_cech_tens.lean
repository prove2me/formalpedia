-- Prove2me | solution 1 for CrystallineSemistableComparison.D.cech_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:00:06.864798+00:00
-- url     : https://prove2.me/submissions/d703ae0d-f620-46d2-8d15-49caad87b67e

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_4e.hex_72.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_CechTens
import Theorems.hex_b2.hex_86.Thm_CrystallineSemistableComparison_D_Leaf_ami_exact
import Theorems.hex_9a.hex_9a.Thm_CrystallineSemistableComparison_D_Leaf_pf_facts
import Theorems.hex_24.hex_64.Thm_CrystallineSemistableComparison_D_Leaf_tens_exact
import Theorems.hex_06.hex_8c.Thm_CrystallineSemistableComparison_D_Leaf_wp_dd
import Theorems.hex_a4.hex_bc.Thm_CrystallineSemistableComparison_D_Leaf_wp_htpy
import Theorems.hex_4f.hex_f1.Thm_CrystallineSemistableComparison_D_Leaf_wp_pf
import Theorems.hex_3e.hex_a9.Thm_GlobalTheory_CompanionTheory_PerfectRing_pf_facts
import Theorems.hex_72.hex_5f.Thm_GlobalTheory_CompanionTheory_PerfectRing_wp_pf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (r : ℕ → R) (N : Type) [AddCommGroup N] [Module R N] (A : Type) [CommRing A] [Algebra R A](B : Type) [CommRing B] [Algebra A B] (K : ℕ → Type) [∀ n, CommRing (K n)] [∀ n, Algebra A (K n)] [∀ n, Algebra R (K n)] [∀ n, IsScalarTower R A (K n)] (ι : ∀ n, Fin n → (B →ₐ[A] K n)) (δ : ∀ n, Fin (n + 1) → (K n →ₐ[A] K (n + 1))), IsRt p r → (∀ a : R, a ≠ 0 → ∃ M : ℕ, a ∣ r 0 ^ M) → Pf p A → Pf p B → Cov p (fun k => algebraMap R A (r k)) B → (∀ n, IsWP (ι n)) → (∀ n k i, (δ n k).comp (ι n i) = ι (n + 1) (k.succAbove i)) → (∀ w : N ⊗[R] K 0, ((alt (δ 0)).restrictScalars R).lTensor N w = 0 → ∀ k, r k • w = 0) ∧ ∀ (n : ℕ) (w : N ⊗[R] K (n + 1)), ((alt (δ (n + 1))).restrictScalars R).lTensor N w = 0 → ∀ k, r k • w ∈ LinearMap.range (((alt (δ n)).restrictScalars R).lTensor N) := by
  intro p _ R _ _ _ r N _ _ A _ _ B _ _ K _ _ _ _ ι δ hr h1 hA hB hc hw hδ
  have hK : ∀ n, Pf p (K n) := fun n => Leaf.wp_pf p A B (K n) n (ι n) (hw n) hA hB
  have dd := Leaf.wp_dd A B K ι δ hw hδ
  obtain ⟨H, hH⟩ := Leaf.wp_htpy A B K ι δ hw hδ
  obtain ⟨e0, e1⟩ := Leaf.ami_exact p A B _ hA hc K (fun n => alt (δ n)) H hK dd hH
  have e1' : ∀ n z, ((alt (δ (n + 1))).restrictScalars R) z = 0 → ∀ k, r k • z ∈ LinearMap.range ((alt (δ n)).restrictScalars R) := by
    intro n z hz k
    obtain ⟨y, hy⟩ := e1 n z hz k
    exact ⟨y, hy.trans (algebraMap_smul A (r k) z)⟩
  have tor : ∀ n (a : R) (x : K n), a ≠ 0 → a • x = 0 → ∀ k, r k • x = 0 := by
    intro n a x ha hx k
    obtain ⟨M, c, hc⟩ := h1 a ha
    rw [Algebra.smul_def]
    refine ((Leaf.pf_facts p (K n) (hK n)).2.2.2.2 (fun k => algebraMap R (K n) (r k)) (fun k => by rw [← map_pow, hr k])).2.2 M x ?_ k
    rw [← map_pow, ← Algebra.smul_def, hc, mul_comm, mul_smul, hx, smul_zero]
  refine ⟨fun w hw k => ?_, fun n => Leaf.tens_exact p R r N _ _ _ _ _ _ ((alt (δ (n + 2))).restrictScalars R) hr
    (dd (n + 1)) (e1' n) (e1' (n + 1)) (tor _)⟩
  obtain ⟨y, hy⟩ := Leaf.tens_exact p R r N PUnit _ _ _ 0 _ ((alt (δ 1)).restrictScalars R) hr (dd 0)
    (fun z hz k => ⟨0, by rw [map_zero, ← algebraMap_smul A, e0 z hz k]⟩) (e1' 0) (tor _) w hw k
  rw [← hy, LinearMap.lTensor_zero, LinearMap.zero_apply]
end CrystallineSemistableComparison.D
