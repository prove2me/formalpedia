-- Prove2me | solution 1 for GlobalTheory.Harm.symO_pi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:30.206047+00:00
-- url     : https://prove2.me/submissions/90bc1791-84af-406d-973c-d7a9cebd5394

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_Harm_ccHom_apply
import Theorems.hex_8c.hex_03.Thm_GlobalTheory_Harm_xForm_mem_symO
import Theorems.hex_fc.hex_5f.Thm_GlobalTheory_Harm_yForm_mem_symO
import Theorems.hex_e8.hex_c1.Thm_GlobalTheory_Harm_symO_le_iff
import Theorems.hex_17.hex_b4.Thm_GlobalTheory_Harm_mem_pi_one_iff
import Theorems.hex_03.hex_12.Thm_GlobalTheory_Harm_span_range_single_eq_pi_one
import Theorems.hex_0a.hex_3e.Thm_GlobalTheory_Harm_map_xForm
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Harm_map_yForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
namespace GlobalTheory.Harm
theorem _root_.solution : symO p q τ (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) =
    (mapAlgHom (σ := Var T p q (Fin n)) (Algebra.ofId (𝓞 K) K)).range := by
  apply le_antisymm
  · refine (symO_le_iff τ).2 ⟨fun t a v hv => ?_, fun t b v hv => ?_⟩
    · exact ⟨xForm t a fun k => ⟨_, map_isIntegral_int (τ t) (mem_pi_one_iff.1 hv k)⟩,
        map_xForm (algebraMap (𝓞 K) K) t a _⟩
    · exact ⟨yForm t b fun k =>
        ⟨_, map_isIntegral_int ((τ t).comp (ccHom E)) (mem_pi_one_iff.1 hv k)⟩,
        map_yForm (algebraMap (𝓞 K) K) t b _⟩
  · rintro _ ⟨Q, rfl⟩
    change mapAlgHom (Algebra.ofId (𝓞 K) K) Q ∈ _
    induction Q using MvPolynomial.induction_on with
    | C r => rw [← algebraMap_eq, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | mul_X P v hP =>
      rw [map_mul]
      refine mul_mem hP ?_
      obtain ⟨t, r, k⟩ := v
      have hk : (Pi.single k 1 : Fin n → E) ∈
          Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E) :=
        span_range_single_eq_pi_one (E := E) ▸ Submodule.subset_span ⟨k, rfl⟩
      have h₁ : (fun l => τ t ((Pi.single k 1 : Fin n → E) l)) = Pi.single k 1 := by
        funext l; simp [Pi.single_apply, apply_ite (τ t)]
      have h₂ : (fun l => τ t (cc ((Pi.single k 1 : Fin n → E) l))) = Pi.single k 1 := by
        funext l; rw [← ccHom_apply]; by_cases h : l = k <;> simp [h]
      change MvPolynomial.map (algebraMap (𝓞 K) K) _ ∈ _
      rw [map_X]
      rcases r with a | b
      · rw [← xForm_single, ← h₁]; exact xForm_mem_symO τ t a hk
      · rw [← yForm_single, ← h₂]; exact yForm_mem_symO τ t b hk
end GlobalTheory.Harm
