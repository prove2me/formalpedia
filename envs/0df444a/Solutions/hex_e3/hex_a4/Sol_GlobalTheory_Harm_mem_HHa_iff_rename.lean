-- Prove2me | solution 1 for GlobalTheory.Harm.mem_HHa_iff_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:42:56.811191+00:00
-- url     : https://prove2.me/submissions/ce13d7dc-e1cf-4d8f-bbf2-a2e9261ca076

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Harm_halfRowEquiv_of_mem
import Theorems.hex_c8.hex_d0.Thm_GlobalTheory_Harm_halfRowEquiv_invol
import Theorems.hex_0f.hex_2a.Thm_GlobalTheory_Harm_half_cases
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_Harm_rename_lap_one
import Theorems.hex_f5.hex_f7.Thm_GlobalTheory_Harm_rename_rowShift
import Theorems.hex_1f.hex_b2.Thm_GlobalTheory_Harm_rowDeg_iff_rename
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_d3.hex_b7.Thm_GlobalTheory_Harm_rowAdd_eq_self_of_forall_int
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
variable {ι : Type} {σ : ι → ι} {Ψ : ι → Prop} {dim : ι → ℕ} {p q : ℕ}
  (hσ : Function.Involutive σ) (hΨ : ∀ τ, ¬ Ψ τ ↔ Ψ (σ τ))
  (hp : ∀ τ, Ψ τ → dim τ = p) (hq : ∀ τ, Ψ τ → dim (σ τ) = q) (n : ℕ)
variable {n}
variable {K : Type} [Field K]
namespace GlobalTheory.Harm
theorem _root_.solution [CharZero K] (a : ι → ℕ → ℕ)
    (P : MvPolynomial (Formalism.L2.Pj.Letter ι dim n) K) :
    P ∈ Formalism.L2.Pj.HHa dim n K σ Ψ a ↔ IsHarmonic (rename (typeLetterEquiv hσ hΨ hp hq n) P) ∧
      (∀ t r, IsWeightedHomogeneous (rowInd t r) (rename (typeLetterEquiv hσ hΨ hp hq n) P)
        (Sum.elim (fun i : Fin p => a t.1 i) (fun j : Fin q => a (σ t.1) j) r)) ∧
      ∀ t r r', RowLT r r' → ∀ s : ℤ, rowAdd t r r' (s : K)
        (rename (typeLetterEquiv hσ hΨ hp hq n) P) = rename (typeLetterEquiv hσ hΨ hp hq n) P := by
  classical
  have inj := rename_injective (R := K) _ (typeLetterEquiv hσ hΨ hp hq n).injective
  have key : ∀ τ (i : Fin (dim τ)),
      Sum.elim (fun x : Fin p => a (halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩).1.1 x)
        (fun y : Fin q => a (σ (halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩).1.1) y)
        (halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩).2 = a τ i := by
    intro τ i
    rcases half_cases hσ hΨ τ with h | ⟨τ', h', rfl⟩
    · rw [halfRowEquiv_of_mem hσ hΨ hp hq h]
      simp
    · rw [halfRowEquiv_invol hσ hΨ hp hq h']
      simp
  have step : ∀ {τ : ι} {i i' : Fin (dim τ)} {t : {τ // Ψ τ}} {r r' : Fin p ⊕ Fin q},
      halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩ = (t, r') → halfRowEquiv hσ hΨ hp hq ⟨τ, i'⟩ = (t, r) →
      ∀ s : K, (Formalism.L2.Pj.rowShift dim n K τ i i' s P = P ↔
        rowAdd t r r' s (rename (typeLetterEquiv hσ hΨ hp hq n) P) =
          rename (typeLetterEquiv hσ hΨ hp hq n) P) := by
    intro τ i i' t r r' h h' s
    rw [← rename_rowShift hσ hΨ hp hq h h' s P]
    exact inj.eq_iff.symm
  simp only [Formalism.L2.Pj.HHa, Set.mem_setOf_eq, Formalism.L2.Pj.harmK, Formalism.L2.Pj.RowInv, Formalism.L2.Pj.RowDeg,
    Submodule.mem_iInf, LinearMap.mem_ker]
  refine and_congr ?_ (and_comm.trans (and_congr ?_ ?_))
  · constructor
    · rintro hP ⟨τ, h⟩ x y
      have := rename_lap_one hσ hΨ hp hq h (x.cast (hp _ h).symm) (y.cast (hq _ h).symm) P
      rw [hP τ h, map_zero] at this
      simpa using this.symm
    · intro hQ τ h i j
      apply inj
      rw [rename_lap_one hσ hΨ hp hq h, map_zero]
      exact hQ _ _ _
  · constructor
    · intro hd t r
      obtain ⟨⟨τ, i⟩, hx⟩ := (halfRowEquiv hσ hΨ hp hq).surjective (t, r)
      have := (rowDeg_iff_rename hσ hΨ hp hq hx P (a τ i)).1 fun m hm => hd m hm τ i
      have k := key τ i
      simp only [hx] at k
      rw [k]
      exact this
    · intro hQ m hm τ i
      have h2 := hQ (halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩).1 (halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩).2
      rw [key τ i] at h2
      exact (rowDeg_iff_rename hσ hΨ hp hq (rfl : halfRowEquiv hσ hΨ hp hq ⟨τ, i⟩ = _) P (a τ i)).2
        h2 m hm
  · constructor
    · intro hP t r r' hrr s
      cases r with
      | inl x =>
        cases r' with
        | inl y =>
          have hxy : x < y := hrr
          have h1 := halfRowEquiv_of_mem hσ hΨ hp hq t.2 (y.cast (hp _ t.2).symm)
          have h2 := halfRowEquiv_of_mem hσ hΨ hp hq t.2 (x.cast (hp _ t.2).symm)
          simp only [Fin.cast_cast, Fin.cast_eq_self, Subtype.coe_eta] at h1 h2
          exact (step h1 h2 s).1 (hP _ _ _ (by simpa using hxy) s)
        | inr y => exact (hrr : False).elim
      | inr x =>
        cases r' with
        | inl y => exact (hrr : False).elim
        | inr y =>
          have hxy : x < y := hrr
          have h1 := halfRowEquiv_invol hσ hΨ hp hq t.2 (y.cast (hq _ t.2).symm)
          have h2 := halfRowEquiv_invol hσ hΨ hp hq t.2 (x.cast (hq _ t.2).symm)
          simp only [Fin.cast_cast, Fin.cast_eq_self, Subtype.coe_eta] at h1 h2
          exact (step h1 h2 s).1 (hP _ _ _ (by simpa using hxy) s)
    · intro hQ τ i i' hlt s
      rcases half_cases hσ hΨ τ with h | ⟨τ', h', rfl⟩
      · refine (step (halfRowEquiv_of_mem hσ hΨ hp hq h i)
          (halfRowEquiv_of_mem hσ hΨ hp hq h i') s).2 ?_
        exact rowAdd_eq_self_of_forall_int
          (hQ ⟨τ, h⟩ (Sum.inl (i'.cast (hp _ h))) (Sum.inl (i.cast (hp _ h)))
            (show i'.cast (hp _ h) < i.cast (hp _ h) by simpa using hlt)) s
      · refine (step (halfRowEquiv_invol hσ hΨ hp hq h' i)
          (halfRowEquiv_invol hσ hΨ hp hq h' i') s).2 ?_
        exact rowAdd_eq_self_of_forall_int
          (hQ ⟨τ', h'⟩ (Sum.inr (i'.cast (hq _ h'))) (Sum.inr (i.cast (hq _ h')))
            (show i'.cast (hq _ h') < i.cast (hq _ h') by simpa using hlt)) s
end GlobalTheory.Harm
