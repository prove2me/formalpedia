-- Prove2me | solution 1 for AehligSchwichtenberg2002V2.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T15:33:43.03096+00:00
-- url     : https://prove2.me/submissions/76d6f7f2-6760-497b-9e20-b7e5b4f18ff7

import Mathlib
import Definitions.hex_a9.hex_15.Def_AehligSchwichtenberg2002V2_Bounds

section -- LambdaToken


namespace AehligSchwichtenberg2002V2

/-- Free occurrences are contained in any typing context. This works with
the platform's set-extensional unions, including nonminimal contexts. -/
theorem type_free_occ_subset {Γ : Context} {t : Term} {τ : Ty} (h : HasType Γ t τ) :
    ∀ v ∈ freeVarOccurrences t, v ∈ Γ := by
  induction h with
  | var x hu =>
    intro v hv
    have hvx : v = x := by simpa [freeVarOccurrences] using hv
    subst v
    exact (hu.2 x).2 (Or.inr (by simp))
  | const => simp [freeVarOccurrences]
  | lam x hu _ ih =>
    intro v hv
    have h := (hu v).1 (ih v (List.mem_filter.mp hv).1)
    have hn : v ≠ x := by simpa using (List.mem_filter.mp hv).2
    exact h.resolve_right (by simpa using hn)
  | app hu _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact (hu.2 v).2 (hv.imp (ih₁ v) (ih₂ v))
  | pair _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact hv.elim (ih₁ v) (ih₂ v)
  | projLeft _ ih =>
    intro v hv
    apply ih
    simpa [freeVarOccurrences] using hv
  | projRight _ ih =>
    intro v hv
    apply ih
    simpa [freeVarOccurrences] using hv
  | boolElim hu _ _ _ ih₁ ih₂ ih₃ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact (hu.2 v).2 (hv.imp (ih₁ v) (fun h => h.elim (ih₂ v) (ih₃ v)))
  | tensorElim x y _ hbody hu _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append, List.mem_filter, bne_iff_ne] at hv
    apply (hu.2 v).2
    rcases hv with hv | ⟨⟨hv, hy⟩, hx⟩
    · exact Or.inl (ih₁ v hv)
    · apply Or.inr
      exact ((hbody.2 v).1 (ih₂ v hv)).resolve_right (by simp [hx,hy])
  | listElim _ _ ih₁ ih₂ =>
    intro v hv
    simp only [freeVarOccurrences, List.mem_append] at hv
    exact hv.elim (ih₁ v) (fun hv₂ => False.elim (List.not_mem_nil (ih₂ v hv₂)))

private def ValidTy : Ty → Prop
  | .diamond => False
  | .bool => True
  | .lolli σ τ => ValidTy σ → ValidTy τ
  | .tensor σ τ => ValidTy σ ∧ ValidTy τ
  | .prod σ τ => ValidTy σ ∧ ValidTy τ
  | .list _ => True

/-- Interpret token type as false. Types are inhabited symbolically when all
actual free variables are inhabited in this model. -/
private theorem typing_sound_free {Γ : Context} {t : Term} {τ : Ty} (ht : HasType Γ t τ) :
    (∀ v ∈ freeVarOccurrences t, ValidTy v.ty) → ValidTy τ := by
  induction ht with
  | var x _ =>
    intro h
    exact h x (by simp [freeVarOccurrences])
  | const _ c =>
    intro _
    cases c <;> simp [Constructor.ty, ValidTy]
    exact And.intro
  | lam x _ _ ih =>
    intro h hx
    apply ih
    intro v hv
    by_cases he : v = x
    · simpa [he] using hx
    · exact h v (by simp [freeVarOccurrences, hv, he])
  | app _ _ _ ihf iha =>
    intro h
    exact (ihf (fun v hv => h v (by simp [freeVarOccurrences,hv])))
      (iha (fun v hv => h v (by simp [freeVarOccurrences,hv])))
  | pair _ _ ih₁ ih₂ =>
    intro h
    exact ⟨ih₁ (fun v hv => h v (by simp [freeVarOccurrences,hv])),
           ih₂ (fun v hv => h v (by simp [freeVarOccurrences,hv]))⟩
  | projLeft _ ih =>
    intro h
    exact (ih (fun v hv => h v (by simp [freeVarOccurrences,hv]))).1
  | projRight _ ih =>
    intro h
    exact (ih (fun v hv => h v (by simp [freeVarOccurrences,hv]))).2
  | boolElim _ _ _ _ _ ih _ =>
    intro h
    exact ih (fun v hv => h v (by simp [freeVarOccurrences,hv]))
  | tensorElim x y _ _ _ _ _ ih₁ ih₂ =>
    intro h
    have hxy := ih₁ (fun v hv => h v (by simp [freeVarOccurrences,hv]))
    apply ih₂
    intro v hv
    by_cases hx : v = x
    · simpa [hx] using hxy.1
    · by_cases hy : v = y
      · simpa [hy] using hxy.2
      · exact h v (by simp [freeVarOccurrences,hv,hx,hy])
  | listElim =>
    exact fun _ h => h

theorem token_has_free_variable {Γ : Context} {t : Term} (ht : HasType Γ t .diamond) :
    Γ ≠ [] ∧ freeVars t ≠ [] := by
  constructor
  · intro hz
    exact typing_sound_free ht (fun v hv => False.elim
      (List.not_mem_nil (hz ▸ type_free_occ_subset ht v hv)))
  · intro hz
    apply typing_sound_free ht
    intro v hv
    have h : v ∈ freeVars t := by simpa [freeVars] using hv
    exact False.elim (List.not_mem_nil (hz ▸ h))

end AehligSchwichtenberg2002V2

end

namespace AehligSchwichtenberg2002V2

theorem _root_.solution {Γ : Context} {t : Term}
    (ht : HasType Γ t .diamond) :
    Γ ≠ [] ∧ freeVars t ≠ [] := token_has_free_variable ht

end AehligSchwichtenberg2002V2
