-- Prove2me | solution 1 for AehligSchwichtenberg2002V2.proposition_3_6
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T16:36:33.544159+00:00
-- url     : https://prove2.me/submissions/4aa45a7c-477f-44c3-ae52-caef000cefd5

import Mathlib
import Definitions.hex_97.hex_09.Def_AehligSchwichtenberg2002V2_Syntax

section -- LambdaInversion


namespace AehligSchwichtenberg2002V2

theorem type_const_eq {Γ : Context} {c : Constructor} {σ : Ty}
    (h : HasType Γ (.const c) σ) : σ = c.ty := by
  cases h
  rfl

/-- Applications of a syntactic head that has one arrow type must use
the disjoint-context linear application rule. -/
theorem inv_application_of_arrow_head {Γ : Context} {f a : Term} {σ α β : Ty}
    (h : HasType Γ (.app f a) σ)
    (only : ∀ {Δ τ}, HasType Δ f τ → τ = .lolli α β) :
    σ = β ∧ ∃ Γf Γa, IsDisjointCtxUnion Γf Γa Γ ∧
      HasType Γf f (.lolli α β) ∧ HasType Γa a α := by
  cases h with
  | app hu ht ha =>
    cases only ht
    exact ⟨rfl,_,_,hu,ht,ha⟩
  | projLeft ht => cases only ht
  | projRight ht => cases only ht
  | boolElim _ ht _ _ => cases only ht
  | tensorElim _ _ _ _ _ ht _ => cases only ht
  | listElim ht _ => cases only ht

theorem inv_iterator {Γ : Context} {l t : Term} {σ : Ty}
    (h : HasType Γ (.app l (.brace t)) σ) :
    ∃ τ ρ, σ = .lolli ρ ρ ∧ HasType Γ l (.list τ) ∧
      HasType [] t (.lolli .diamond (.lolli τ (.lolli ρ ρ))) := by
  cases h with
  | app _ _ ht => cases ht
  | listElim hl ht => exact ⟨_,_,rfl,hl,ht⟩

theorem inv_iterator_application {Γ : Context} {l t s : Term} {σ : Ty}
    (h : HasType Γ (.app (.app l (.brace t)) s) σ) :
    ∃ τ Γl Γs, IsDisjointCtxUnion Γl Γs Γ ∧ HasType Γl l (.list τ) ∧
      HasType [] t (.lolli .diamond (.lolli τ (.lolli σ σ))) ∧ HasType Γs s σ := by
  cases h with
  | app hu ht hs =>
    obtain ⟨τ,ρ,he,hl,hbody⟩ := inv_iterator ht
    cases he
    exact ⟨τ,_,_,hu,hl,hbody,hs⟩
  | projLeft ht => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | projRight ht => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | boolElim _ ht _ _ => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | tensorElim _ _ _ _ _ ht _ => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he
  | listElim ht _ => obtain ⟨_,_,he,_,_⟩ := inv_iterator ht; cases he

theorem type_tensor_partial_eq {Γ : Context} {τ ρ σ : Ty} {t : Term}
    (h : HasType Γ (.app (.const (.tensorPair τ ρ)) t) σ) :
    σ = .lolli ρ (.tensor τ ρ) :=
  (inv_application_of_arrow_head h (fun ht => type_const_eq ht)).1

theorem type_tensor_intro_eq {Γ : Context} {τ ρ σ : Ty} {t s : Term}
    (h : HasType Γ (.app (.app (.const (.tensorPair τ ρ)) t) s) σ) :
    σ = .tensor τ ρ :=
  (inv_application_of_arrow_head h (fun ht => type_tensor_partial_eq ht)).1

theorem type_cons1_eq {Γ : Context} {τ σ : Ty} {a : Term}
    (h : HasType Γ (.app (.const (.cons τ)) a) σ) :
    σ = .lolli τ (.lolli (.list τ) (.list τ)) :=
  (inv_application_of_arrow_head h (fun ht => type_const_eq ht)).1

theorem type_cons2_eq {Γ : Context} {τ σ : Ty} {d a : Term}
    (h : HasType Γ (.app (.app (.const (.cons τ)) d) a) σ) :
    σ = .lolli (.list τ) (.list τ) :=
  (inv_application_of_arrow_head h (fun ht => type_cons1_eq ht)).1

theorem type_cons3_eq {Γ : Context} {τ σ : Ty} {d a l : Term}
    (h : HasType Γ (.app (.app (.app (.const (.cons τ)) d) a) l) σ) :
    σ = .list τ :=
  (inv_application_of_arrow_head h (fun ht => type_cons2_eq ht)).1

end AehligSchwichtenberg2002V2

end

section -- LambdaCanonical


namespace AehligSchwichtenberg2002V2

private inductive ArrowHead : Term → Prop where
  | lambda (x : Var) (t : Term) : ArrowHead (.lam x t)
  | cons0 (τ : Ty) : ArrowHead (.const (.cons τ))
  | cons1 (τ : Ty) (d : Term) : ArrowHead (.app (.const (.cons τ)) d)
  | cons2 (τ : Ty) (d a : Term) : ArrowHead (.app (.app (.const (.cons τ)) d) a)
  | tensor0 (τ ρ : Ty) : ArrowHead (.const (.tensorPair τ ρ))
  | tensor1 (τ ρ : Ty) (t : Term) : ArrowHead (.app (.const (.tensorPair τ ρ)) t)
  | iterator (l t : Term) : IsListTerm l → ArrowHead (.app l (.brace t))

private inductive NormalShape : Term → Ty → Prop where
  | token {x : Var} : x.ty = .diamond → NormalShape (.var x) .diamond
  | tt : NormalShape (.const .tt) .bool
  | ff : NormalShape (.const .ff) .bool
  | list {l : Term} {τ : Ty} : IsListTerm l → NormalShape l (.list τ)
  | product {t s : Term} {τ ρ : Ty} : NormalShape (.pair t s) (.prod τ ρ)
  | tensor {t s : Term} {τ ρ : Ty} :
      NormalShape (.app (.app (.const (.tensorPair τ ρ)) t) s) (.tensor τ ρ)
  | arrow {t : Term} {τ ρ : Ty} : ArrowHead t → NormalShape t (.lolli τ ρ)

theorem normal_app_left {f a : Term} (h : IsNormal (.app f a)) : IsNormal f := by
  rintro ⟨r,hr⟩
  exact h ⟨_, .appLeft a hr⟩

theorem normal_app_right {f a : Term} (h : IsNormal (.app f a)) : IsNormal a := by
  rintro ⟨r,hr⟩
  exact h ⟨_, .appRight f hr⟩

theorem almost_app_left {f a : Term} (h : IsAlmostClosed (.app f a)) :
    IsAlmostClosed f := by
  intro v hv
  have hm : v ∈ freeVarOccurrences f := by simpa [freeVars] using hv
  exact h v (by simpa [freeVars,freeVarOccurrences] using List.mem_append_left _ hm)

theorem almost_app_right {f a : Term} (h : IsAlmostClosed (.app f a)) :
    IsAlmostClosed a := by
  intro v hv
  have hm : v ∈ freeVarOccurrences a := by simpa [freeVars] using hv
  exact h v (by simpa [freeVars,freeVarOccurrences] using List.mem_append_right _ hm)

theorem list_term_first {l : Term} (h : IsListTerm l) :
    (∃ τ, l = .const (.nil τ)) ∨
    (∃ τ d a s, l = .app (.app (.app (.const (.cons τ)) d) a) s ∧ IsListTerm s) := by
  obtain ⟨k,hk⟩ := h
  cases l <;> try simp [listEntryCount] at hk
  case const c =>
    cases c <;> simp [listEntryCount] at hk
    exact Or.inl ⟨_,rfl⟩
  case app f s =>
    cases f <;> try simp [listEntryCount] at hk
    case app f a =>
      cases f <;> try simp [listEntryCount] at hk
      case app f d =>
        cases f <;> try simp [listEntryCount] at hk
        case const c =>
          cases c <;> try simp [listEntryCount] at hk
          case cons τ =>
            cases hs : listEntryCount s with
            | none => simp [listEntryCount,hs] at hk
            | some j => exact Or.inr ⟨τ,d,a,s,rfl,⟨j,hs⟩⟩

private theorem normal_linear_application {Γ : Context} {f a : Term} {α β : Ty}
    (htf : HasType Γ f (.lolli α β)) (hf : NormalShape f (.lolli α β))
    (ha : NormalShape a α) (hn : IsNormal (.app f a)) :
    NormalShape (.app f a) β := by
  cases hf with
  | arrow h =>
    cases h with
    | lambda x t => exact (hn ⟨_, .conv (.beta x t a)⟩).elim
    | cons0 τ =>
      have he := type_const_eq htf
      cases he
      exact .arrow (.cons1 _ a)
    | cons1 τ d =>
      have he := type_cons1_eq htf
      cases he
      exact .arrow (.cons2 _ d a)
    | cons2 τ d b =>
      have he := type_cons2_eq htf
      cases he
      cases ha with
      | list hl =>
        obtain ⟨j,hj⟩ := hl
        exact .list ⟨j+1,by simp [listEntryCount,hj]⟩
    | tensor0 τ ρ =>
      have he := type_const_eq htf
      cases he
      exact .arrow (.tensor1 _ _ a)
    | tensor1 τ ρ t =>
      have he := type_tensor_partial_eq htf
      cases he
      exact .tensor
    | iterator l t hl =>
      rcases list_term_first hl with ⟨τ,rfl⟩ | ⟨τ,d,b,s,rfl,hs⟩
      · exact (hn ⟨_, .conv (.iterNil τ t a)⟩).elim
      · exact (hn ⟨_, .conv (.iterCons τ d b s t a hs)⟩).elim

private theorem almost_closed_normal_shape {Γ : Context} {t : Term} {τ : Ty}
    (ht : HasType Γ t τ) (ha : IsAlmostClosed t) (hn : IsNormal t) :
    NormalShape t τ := by
  induction ht with
  | var x _ =>
    have hx := ha x (by simp [freeVars,freeVarOccurrences])
    rw [hx]
    exact .token hx
  | const Γ c =>
    cases c with
    | tt => exact .tt
    | ff => exact .ff
    | nil τ => exact .list ⟨0,rfl⟩
    | cons τ => exact .arrow (.cons0 τ)
    | tensorPair τ ρ => exact .arrow (.tensor0 τ ρ)
  | lam _ _ _ _ => exact .arrow (.lambda _ _)
  | app _ hf _ ihf iha =>
    exact normal_linear_application hf (ihf (almost_app_left ha) (normal_app_left hn))
      (iha (almost_app_right ha) (normal_app_right hn)) hn
  | pair _ _ _ _ => exact .product
  | projLeft _ ih =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | product => exact (hn ⟨_, .conv (.projTt _ _)⟩).elim
  | projRight _ ih =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | product => exact (hn ⟨_, .conv (.projFf _ _)⟩).elim
  | boolElim _ _ _ _ ih _ _ =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | tt => exact (hn ⟨_, .conv (.ifTt _ _)⟩).elim
    | ff => exact (hn ⟨_, .conv (.ifFf _ _)⟩).elim
  | tensorElim x y hxy _ _ _ _ ih _ =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | tensor => exact (hn ⟨_, .conv (.tensorBeta _ _ _ _ x y _ rfl rfl hxy)⟩).elim
  | listElim _ _ ih _ =>
    cases ih (almost_app_left ha) (normal_app_left hn) with
    | list hl => exact .arrow (.iterator _ _ hl)

theorem canonical_forms {Γ : Context} {t : Term}
    (hac : IsAlmostClosed t) (hnorm : IsNormal t) :
    (∀ τ : Ty, HasType Γ t (.list τ) → IsListTerm t) ∧
    (HasType Γ t .bool → t = .const .tt ∨ t = .const .ff) ∧
    (HasType Γ t .diamond → ∃ x : Var, x.ty = .diamond ∧ t = .var x) := by
  refine ⟨?_,?_,?_⟩
  · intro τ ht
    cases almost_closed_normal_shape ht hac hnorm with
    | list hl => exact hl
  · intro ht
    cases almost_closed_normal_shape ht hac hnorm with
    | tt => exact Or.inl rfl
    | ff => exact Or.inr rfl
  · intro ht
    cases almost_closed_normal_shape ht hac hnorm with
    | token hx => exact ⟨_,hx,rfl⟩

end AehligSchwichtenberg2002V2

end

namespace AehligSchwichtenberg2002V2

theorem _root_.solution {Γ : Context} {t : Term}
    (hac : IsAlmostClosed t) (hnorm : IsNormal t) :
    (∀ τ : Ty, HasType Γ t (.list τ) → IsListTerm t) ∧
    (HasType Γ t .bool → t = .const .tt ∨ t = .const .ff) ∧
    (HasType Γ t .diamond → ∃ x : Var, x.ty = .diamond ∧ t = .var x) := canonical_forms hac hnorm

end AehligSchwichtenberg2002V2
