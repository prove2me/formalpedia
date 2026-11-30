-- Prove2me | solution 1 for BergerSchwichtenberg1991V2.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-29T19:13:39.305493+00:00
-- url     : https://prove2.me/submissions/966c8f2e-b402-4811-af95-145c5174eb0f

import Definitions.hex_ec.hex_03.Def_BergerSchwichtenberg1991V2_Models
import Theorems.hex_a1.hex_9a.Thm_BergerSchwichtenberg1991V2_lemma_2
import Theorems.hex_96.hex_7a.Thm_BergerSchwichtenberg1991V2_lemma_4
import Theorems.hex_ad.hex_11.Thm_BergerSchwichtenberg1991V2_lemma_5

set_option autoImplicit false

open BergerSchwichtenberg1991V2

universe u

/-! ## Basic numeric, typing, and free-variable utilities -/

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split <;> omega

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split <;> omega

private def tySize : Ty → Nat
  | .base => 1
  | .arr ρ σ => tySize ρ + tySize σ + 1

private theorem hasType_unique {t : Term} {τ₁ τ₂ : Ty}
    (h₁ : HasType t τ₁) (h₂ : HasType t τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | var x =>
    cases h₂
    rfl
  | app ht₁ _ iht _ =>
    cases h₂ with
    | app ht₂ _ =>
      have h := iht ht₂
      injection h with _ hcod
  | lam x _ ih =>
    cases h₂ with
    | lam _ hs₂ =>
      exact congrArg (Ty.arr x.ty) (ih hs₂)

private theorem neutral_hasType_eq {τ₁ τ₂ : Ty} {t : Term}
    (hn : IsLongBetaNeutral τ₁ t) (ht : HasType t τ₂) : τ₁ = τ₂ := by
  induction t generalizing τ₁ τ₂ with
  | var y =>
    cases hn
    cases ht
    rfl
  | app u v ihu _ =>
    cases hn with
    | app hnu _ =>
      cases ht with
      | app htu _ =>
        have h := ihu hnu htu
        injection h with _ hcod
  | lam _ _ _ => cases hn

private theorem freeVarOccurrences_sub_allVars {v : Var} {t : Term}
    (h : v ∈ freeVarOccurrences t) : v ∈ allVars t := by
  induction t with
  | var x =>
    simpa [freeVarOccurrences, allVars] using h
  | app r s ihr ihs =>
    simp [freeVarOccurrences] at h
    simp only [allVars]
    cases h with
    | inl hr => exact List.mem_append_left _ (ihr hr)
    | inr hs => exact List.mem_append_right _ (ihs hs)
  | lam x body ih =>
    rw [freeVarOccurrences, List.mem_filter] at h
    exact List.Mem.tail _ (ih h.1)

private theorem named_le_maxNamedId_allVars {n : Nat} {ρ : Ty} {t : Term}
    (h : (⟨.named n, ρ⟩ : Var) ∈ allVars t) : n ≤ maxNamedId t := by
  induction t with
  | var w =>
    have hw : (⟨.named n, ρ⟩ : Var) = w := by simpa [allVars] using h
    rw [← hw]
    exact Nat.le_refl n
  | app r s ihr ihs =>
    simp [allVars] at h
    simp only [maxNamedId]
    cases h with
    | inl hr => exact Nat.le_trans (ihr hr) (nat_le_max_left _ _)
    | inr hs => exact Nat.le_trans (ihs hs) (nat_le_max_right _ _)
  | lam w body ih =>
    cases h with
    | head =>
      simp only [maxNamedId]
      exact nat_le_max_left _ _
    | tail _ hbody =>
      have hle := ih hbody
      cases w with
      | mk wname wty =>
        cases wname with
        | named m =>
          simp only [maxNamedId]
          exact Nat.le_trans hle (nat_le_max_right _ _)
        | indexed _ =>
          simp only [maxNamedId]
          exact hle

private theorem named_not_mem_allVars {n : Nat} {ρ : Ty} {t : Term}
    (h : maxNamedId t < n) : (⟨.named n, ρ⟩ : Var) ∉ allVars t := by
  intro hmem
  have hle := named_le_maxNamedId_allVars hmem
  omega

private theorem isClosed_of_fv_sub {r s : Term}
    (hsub : ∀ v ∈ freeVarOccurrences s, v ∈ freeVarOccurrences r)
    (hc : IsClosed r) : IsClosed s := by
  unfold IsClosed freeVars at *
  cases h : (freeVarOccurrences s).eraseDups with
  | nil => rfl
  | cons v vs =>
    have hv_ed : v ∈ (freeVarOccurrences s).eraseDups := by rw [h]; exact List.Mem.head _
    have hv_s : v ∈ freeVarOccurrences s := List.mem_eraseDups.1 hv_ed
    have hv_r : v ∈ freeVarOccurrences r := hsub v hv_s
    have hv_r_ed : v ∈ (freeVarOccurrences r).eraseDups := List.mem_eraseDups.2 hv_r
    rw [hc] at hv_r_ed
    cases hv_r_ed

private theorem not_mem_freeVars_of_not_mem_allVars {v : Var} {t : Term}
    (h : v ∉ allVars t) : v ∉ freeVars t := by
  intro hmem
  exact h (freeVarOccurrences_sub_allVars (List.mem_eraseDups.1 hmem))

/-! ## Renaming and single substitution: typing, normal forms, free variables, semantics -/

private theorem hasType_renameFreeVar {r : Term} {ρ : Ty} {x y : Var}
    (ht : HasType r ρ) (hty : y.ty = x.ty) : HasType (renameFreeVar r x y) ρ := by
  induction ht with
  | var v =>
    simp only [renameFreeVar]
    by_cases hvx : v = x
    · subst hvx
      simp [hty ▸ HasType.var y]
    · simp [hvx, HasType.var v]
  | app _ _ iht ihs =>
    exact HasType.app iht ihs
  | lam v _ ih =>
    simp only [renameFreeVar]
    by_cases hvx : v = x
    · subst hvx
      simp only [beq_self_eq_true, ↓reduceIte]
      exact HasType.lam v ‹_›
    · simp [hvx, HasType.lam v ih]

private theorem renameFreeVar_normal_neutral (r : Term) (x y : Var) (hty : y.ty = x.ty) :
    ∀ ρ : Ty,
      (IsLongBetaNeutral ρ r → IsLongBetaNeutral ρ (renameFreeVar r x y)) ∧
      (IsLongBetaNormal ρ r → IsLongBetaNormal ρ (renameFreeVar r x y)) := by
  induction r with
  | var v =>
    intro ρ
    have hn : IsLongBetaNeutral ρ (.var v) → IsLongBetaNeutral ρ (renameFreeVar (.var v) x y) := by
      intro h
      cases h
      simp only [renameFreeVar]
      by_cases hvx : v = x
      · subst hvx
        simp [hty ▸ IsLongBetaNeutral.var y]
      · simp [hvx, IsLongBetaNeutral.var v]
    refine ⟨hn, fun h => ?_⟩
    cases h with
    | baseNeutral hneut => exact IsLongBetaNormal.baseNeutral (hn hneut)
  | app t s iht ihs =>
    intro ρ
    have hn : IsLongBetaNeutral ρ (.app t s) → IsLongBetaNeutral ρ (renameFreeVar (.app t s) x y) := by
      intro h
      cases h with
      | @app _ _ σ _ hnt hns =>
        exact IsLongBetaNeutral.app ((iht (.arr σ ρ)).1 hnt) ((ihs σ).2 hns)
    refine ⟨hn, fun h => ?_⟩
    cases h with
    | baseNeutral hneut => exact IsLongBetaNormal.baseNeutral (hn hneut)
  | lam v body ih =>
    intro ρ
    refine ⟨(by intro h; cases h), fun h => ?_⟩
    cases h with
    | baseNeutral hneut =>
      exact False.elim ((fun {τ} (h : IsLongBetaNeutral τ (.lam v body)) => by cases h) hneut)
    | @lam _ σ _ hbody =>
      simp only [renameFreeVar]
      by_cases hvx : v = x
      · subst hvx
        simp [IsLongBetaNormal.lam v hbody]
      · simp [hvx, IsLongBetaNormal.lam v ((ih σ).2 hbody)]

private theorem fv_renameFreeVar {w : Var} {r : Term} {x y : Var}
    (hw : w ∈ freeVarOccurrences (renameFreeVar r x y)) :
    w = y ∨ (w ∈ freeVarOccurrences r ∧ w ≠ x) := by
  induction r with
  | var v =>
    simp only [renameFreeVar] at hw
    by_cases hvx : v = x
    · subst hvx
      simp [freeVarOccurrences] at hw
      exact Or.inl hw
    · simp [hvx, freeVarOccurrences] at hw
      subst hw
      exact Or.inr ⟨by simp [freeVarOccurrences], hvx⟩
  | app t s iht ihs =>
    simp only [renameFreeVar, freeVarOccurrences] at hw
    cases List.mem_append.1 hw with
    | inl ht =>
      rcases iht ht with rfl | ⟨hwt, hwx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨List.mem_append_left _ hwt, hwx⟩
    | inr hs =>
      rcases ihs hs with rfl | ⟨hws, hwx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨List.mem_append_right _ hws, hwx⟩
  | lam v body ih =>
    simp only [renameFreeVar] at hw
    by_cases hvx : v = x
    · subst hvx
      simp only [beq_self_eq_true, ↓reduceIte] at hw
      rw [freeVarOccurrences, List.mem_filter] at hw
      exact Or.inr ⟨by rw [freeVarOccurrences, List.mem_filter]; exact hw, by simpa using hw.2⟩
    · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte] at hw
      rw [freeVarOccurrences, List.mem_filter] at hw
      rcases ih hw.1 with rfl | ⟨hwb, hwx⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, hwx⟩
        rw [freeVarOccurrences, List.mem_filter]
        exact ⟨hwb, hw.2⟩

private theorem eval_cast_term (L : LambdaModel.{u}) {r₁ r₂ : Term} {ρ : Ty}
    (heq : r₁ = r₂) (h₁ : HasType r₁ ρ) (h₂ : HasType r₂ ρ) (η : L.Env) :
    L.eval h₁ η = L.eval h₂ η := by
  subst heq
  rfl

private theorem eval_renameFreeVar (L : LambdaModel.{u}) {ρ : Ty} {body : Term}
    (v : Var) (v'Name : VarName)
    (hbody : HasType body ρ)
    (hbody' : HasType (renameFreeVar body v ⟨v'Name, v.ty⟩) ρ)
    (hv' : (⟨v'Name, v.ty⟩ : Var) ∉ allVars body)
    (η₁ η₂ : L.Env)
    (hvv' : L.eqM v.ty (η₁ ⟨v'Name, v.ty⟩) (η₂ v))
    (hother : ∀ w ∈ freeVarOccurrences body, w ≠ v → L.eqM w.ty (η₁ w) (η₂ w)) :
    L.eqM ρ (L.eval hbody' η₁) (L.eval hbody η₂) := by
  let v' : Var := ⟨v'Name, v.ty⟩
  induction hbody generalizing η₁ η₂ with
  | var w =>
    by_cases hwv : w = v
    · subst hwv
      have hren : renameFreeVar (.var w) w v' = .var v' := by simp [renameFreeVar]
      have hev1 : L.eval hbody' η₁ = L.eval (.var v') η₁ :=
        eval_cast_term L hren hbody' (.var v') η₁
      rw [hev1]
      exact L.eqM_trans _ (L.eval_var v' η₁)
        (L.eqM_trans _ hvv' (L.eqM_symm _ (L.eval_var w η₂)))
    · have hren : renameFreeVar (.var w) v v' = .var w := by
        simp [renameFreeVar, beq_false_of_ne hwv]
      have hev1 : L.eval hbody' η₁ = L.eval (.var w) η₁ :=
        eval_cast_term L hren hbody' (.var w) η₁
      rw [hev1]
      have hweq := hother w (by simp [freeVarOccurrences]) hwv
      exact L.eqM_trans _ (L.eval_var w η₁)
        (L.eqM_trans _ hweq (L.eqM_symm _ (L.eval_var w η₂)))
  | @app t s α β ht hs iht ihs =>
    have ht' : HasType (renameFreeVar t v v') (.arr α β) := hasType_renameFreeVar ht rfl
    have hs' : HasType (renameFreeVar s v v') α := hasType_renameFreeVar hs rfl
    have hv't : v' ∉ allVars t := fun hm => hv' (List.mem_append_left _ hm)
    have hv's : v' ∉ allVars s := fun hm => hv' (List.mem_append_right _ hm)
    have heq_t := iht ht' hv't η₁ η₂ hvv' (fun w hw => hother w (List.mem_append_left _ hw))
    have heq_s := ihs hs' hv's η₁ η₂ hvv' (fun w hw => hother w (List.mem_append_right _ hw))
    have happ : L.eval hbody' η₁ = L.eval (.app ht' hs') η₁ := rfl
    rw [happ]
    exact L.eqM_trans _ (L.eval_app ht' hs' η₁)
      (L.eqM_trans _ (L.appM_congr heq_t heq_s) (L.eqM_symm _ (L.eval_app ht hs η₂)))
  | @lam u s σ hs ih =>
    have hv'u : v' ≠ u := fun heq => hv' (by subst heq; exact List.Mem.head _)
    have hv's : v' ∉ allVars s := fun hm => hv' (List.Mem.tail _ hm)
    by_cases huv : u = v
    · subst huv
      have hren : renameFreeVar (.lam u s) u v' = .lam u s := by simp [renameFreeVar]
      have hlam : L.eval hbody' η₁ = L.eval (.lam u hs) η₁ :=
        eval_cast_term L hren hbody' (.lam u hs) η₁
      rw [hlam]
      apply L.eval_congr_env (.lam u hs)
      intro w hw
      rw [freeVarOccurrences, List.mem_filter] at hw
      have hwu : w ≠ u := by simpa using hw.2
      exact hother w (by rw [freeVarOccurrences, List.mem_filter]; exact hw) hwu
    · have hren : renameFreeVar (.lam u s) v v' = .lam u (renameFreeVar s v v') := by
        simp [renameFreeVar, beq_false_of_ne huv]
      have hs' : HasType (renameFreeVar s v v') σ := hasType_renameFreeVar hs rfl
      have hlam : L.eval hbody' η₁ = L.eval (.lam u hs') η₁ :=
        eval_cast_term L hren hbody' (.lam u hs') η₁
      rw [hlam]
      apply L.extensional
      intro a
      refine L.eqM_trans _ (L.eval_lam u hs' η₁ a)
        (L.eqM_trans _ (ih hs' hv's (L.updateEnv η₁ u a) (L.updateEnv η₂ u a) ?_ ?_)
          (L.eqM_symm _ (L.eval_lam u hs η₂ a)))
      · rw [L.updateEnv_of_ne η₁ a hv'u, L.updateEnv_of_ne η₂ a (Ne.symm huv)]
        exact hvv'
      · intro w hw hwv
        by_cases hwu : w = u
        · subst hwu
          simpa using L.eqM_refl w.ty a
        · rw [L.updateEnv_of_ne η₁ a hwu, L.updateEnv_of_ne η₂ a hwu]
          exact hother w (by rw [freeVarOccurrences, List.mem_filter]; exact ⟨hw, by simpa using hwu⟩) hwv

private theorem hasType_applySubst {r : Term} {ρ : Ty} {θ : Substitution}
    (ht : HasType r ρ) (hθ : IsWellTypedSubst θ) : HasType (applySubst θ r) ρ := by
  induction ht generalizing θ with
  | var x =>
    rw [applySubst]
    exact hθ x
  | app _ _ iht ihu =>
    rw [applySubst]
    exact HasType.app (iht hθ) (ihu hθ)
  | lam v body ih =>
    rw [applySubst]
    dsimp only
    split
    · refine HasType.lam _ (ih ?_)
      intro y
      simp only [updateSubst]
      by_cases hyv : y = v
      · subst hyv; simp [HasType.var]
      · simp [beq_false_of_ne hyv, hθ y]
    · refine HasType.lam _ (ih ?_)
      intro y
      simp only [updateSubst]
      by_cases hyv : y = v
      · subst hyv; simp [HasType.var]
      · simp [beq_false_of_ne hyv, hθ y]

private theorem applySubst_idSubst (r : Term) : applySubst idSubst r = r := by
  induction r with
  | var x => rw [applySubst]; rfl
  | app t u iht ihu =>
    rw [applySubst, iht, ihu]
  | lam v body ih =>
    rw [applySubst]
    dsimp only
    have hnotmem :
        v ∉ (((freeVars body).filter (· != v)).map idSubst).foldr
          (fun t acc => freeVarOccurrences t ++ acc) [] := by
      have aux : ∀ (l : List Var), (∀ y ∈ l, y ≠ v) →
          v ∉ (l.map idSubst).foldr (fun t acc => freeVarOccurrences t ++ acc) [] := by
        intro l hl
        induction l with
        | nil => simp
        | cons y ys ihys =>
          simp only [List.map, List.foldr, idSubst, freeVarOccurrences, List.singleton_append,
            List.mem_cons, not_or]
          exact ⟨Ne.symm (hl y (List.Mem.head _)),
            ihys (fun z hz => hl z (List.Mem.tail _ hz))⟩
      apply aux
      intro y hy
      rw [List.mem_filter] at hy
      simpa using hy.2
    rw [if_neg hnotmem]
    have hupd : updateSubst idSubst v (.var v) = idSubst := by
      funext y
      simp only [updateSubst, idSubst]
      by_cases hyv : y = v
      · subst hyv; simp
      · simp [beq_false_of_ne hyv]
    rw [hupd, ih]

/-! ## Normalization to long β-normal form via η-expansion and hereditary substitution -/

private theorem etaExpand_spec (L : LambdaModel.{u}) (ρ : Ty) :
    ∀ (t : Term) (ht : HasType t ρ),
      IsLongBetaNeutral ρ t →
      ∃ (tStar : Term) (htStar : HasType tStar ρ),
        IsLongBetaNormal ρ tStar ∧
        BetaEtaEq t tStar ∧
        (∀ w ∈ freeVarOccurrences tStar, w ∈ freeVarOccurrences t) ∧
        (∀ η : L.Env, L.eqM ρ (L.eval ht η) (L.eval htStar η)) := by
  induction ρ with
  | base =>
    intro t ht hneut
    exact ⟨t, ht, .baseNeutral hneut, .refl t, fun _ h => h, fun η => L.eqM_refl .base _⟩
  | arr σ τ ihσ ihτ =>
    intro t ht hneut
    let x : Var := ⟨.named (maxNamedId t + 1), σ⟩
    have hx_all : x ∉ allVars t := named_not_mem_allVars (Nat.lt_succ_self _)
    have hx_fv : x ∉ freeVars t := not_mem_freeVars_of_not_mem_allVars hx_all
    obtain ⟨xStar, hxStar_t, hxStar_norm, hxStar_be, hxStar_fv, hxStar_ev⟩ :=
      ihσ (.var x) (.var x) (.var x)
    have htx_t : HasType (.app t xStar) τ := .app ht hxStar_t
    have htx_neut : IsLongBetaNeutral τ (.app t xStar) := .app hneut hxStar_norm
    obtain ⟨body, hbody_t, hbody_norm, hbody_be, hbody_fv, hbody_ev⟩ :=
      ihτ (.app t xStar) htx_t htx_neut
    refine ⟨.lam x body, .lam x hbody_t, .lam x hbody_norm, ?_, ?_, ?_⟩
    · exact BetaEtaEq.trans
        (BetaEtaEq.symm (BetaEtaEq.eta x t hx_fv))
        (BetaEtaEq.lam x (BetaEtaEq.trans (BetaEtaEq.app (.refl t) hxStar_be) hbody_be))
    · intro w hw
      rw [freeVarOccurrences, List.mem_filter] at hw
      have hwx : w ≠ x := by simpa using hw.2
      have hmem := hbody_fv w hw.1
      simp only [freeVarOccurrences, List.mem_append] at hmem
      cases hmem with
      | inl hwt => exact hwt
      | inr hwxStar =>
        have hmem_x := hxStar_fv w hwxStar
        simp [freeVarOccurrences] at hmem_x
        exact (hwx hmem_x).elim
    · intro η
      apply L.extensional
      intro a
      refine L.eqM_trans _ ?_ (L.eqM_symm _ (L.eval_lam x hbody_t η a))
      refine L.eqM_trans _ ?_ (hbody_ev (L.updateEnv η x a))
      refine L.eqM_trans _ ?_ (L.eqM_symm _ (L.eval_app ht hxStar_t (L.updateEnv η x a)))
      apply L.appM_congr
      · apply L.eval_congr_env ht
        intro w hw
        have hwx : w ≠ x := fun heq => hx_all (heq ▸ freeVarOccurrences_sub_allVars hw)
        rw [L.updateEnv_of_ne η a hwx]
        exact L.eqM_refl w.ty (η w)
      · refine L.eqM_trans _ ?_ (hxStar_ev (L.updateEnv η x a))
        have hxev : L.eqM σ (L.eval (.var x) (L.updateEnv η x a)) a := by
          simpa using L.eval_var x (L.updateEnv η x a)
        exact L.eqM_symm _ hxev

private theorem hsubst_all (L : LambdaModel.{u}) :
    ∀ (k : Nat) (σ : Ty), tySize σ ≤ k →
      ∀ (s : Term) (hs : HasType s σ), IsLongBetaNormal σ s →
      ∀ (x : Var) (hx : x.ty = σ),
      ∀ (n : Nat) (r : Term), rawSize r ≤ n →
      ∀ (τ : Ty) (hr : HasType r τ),
        (IsLongBetaNeutral τ r →
          ∃ (out : Term) (hout : HasType out τ),
            (IsLongBetaNeutral τ out ∨ (IsLongBetaNormal τ out ∧ tySize τ ≤ tySize σ)) ∧
            BetaEtaEq (substTerm r x s) out ∧
            (∀ w ∈ freeVarOccurrences out, (w ∈ freeVarOccurrences r ∧ w ≠ x) ∨ w ∈ freeVarOccurrences s) ∧
            (∀ η : L.Env, L.eqM τ (L.eval hout η) (L.eval hr (L.updateEnv η x (hx.symm ▸ L.eval hs η))))) ∧
        (IsLongBetaNormal τ r →
          ∃ (out : Term) (hout : HasType out τ),
            IsLongBetaNormal τ out ∧
            BetaEtaEq (substTerm r x s) out ∧
            (∀ w ∈ freeVarOccurrences out, (w ∈ freeVarOccurrences r ∧ w ≠ x) ∨ w ∈ freeVarOccurrences s) ∧
            (∀ η : L.Env, L.eqM τ (L.eval hout η) (L.eval hr (L.updateEnv η x (hx.symm ▸ L.eval hs η))))) := by
  intro k
  induction k with
  | zero =>
    intro σ hσ
    cases σ <;> simp [tySize] at hσ
  | succ k ihk =>
    intro σ hσ s hs hns x hx n
    induction n with
    | zero =>
      intro r hrn
      cases r <;> simp [rawSize] at hrn
    | succ n ihn =>
      intro r hrn τ hr
      have norm_of_neut :
          (IsLongBetaNeutral τ r →
            ∃ (out : Term) (hout : HasType out τ),
              (IsLongBetaNeutral τ out ∨ (IsLongBetaNormal τ out ∧ tySize τ ≤ tySize σ)) ∧
              BetaEtaEq (substTerm r x s) out ∧
              (∀ w ∈ freeVarOccurrences out, (w ∈ freeVarOccurrences r ∧ w ≠ x) ∨ w ∈ freeVarOccurrences s) ∧
              (∀ η : L.Env, L.eqM τ (L.eval hout η) (L.eval hr (L.updateEnv η x (hx.symm ▸ L.eval hs η))))) →
          (τ = .base → IsLongBetaNeutral .base r →
            ∃ (out : Term) (hout : HasType out τ),
              IsLongBetaNormal τ out ∧
              BetaEtaEq (substTerm r x s) out ∧
              (∀ w ∈ freeVarOccurrences out, (w ∈ freeVarOccurrences r ∧ w ≠ x) ∨ w ∈ freeVarOccurrences s) ∧
              (∀ η : L.Env, L.eqM τ (L.eval hout η) (L.eval hr (L.updateEnv η x (hx.symm ▸ L.eval hs η))))) := by
        intro hneut_res hτ hnb
        subst hτ
        obtain ⟨out, hout, hkind, hbe, hfv, hev⟩ := hneut_res hnb
        refine ⟨out, hout, ?_, hbe, hfv, hev⟩
        rcases hkind with hno | ⟨hnm, _⟩
        · exact .baseNeutral hno
        · exact hnm
      cases r with
      | var y =>
        have hneut_case : IsLongBetaNeutral τ (.var y) →
            ∃ (out : Term) (hout : HasType out τ),
              (IsLongBetaNeutral τ out ∨ (IsLongBetaNormal τ out ∧ tySize τ ≤ tySize σ)) ∧
              BetaEtaEq (substTerm (.var y) x s) out ∧
              (∀ w ∈ freeVarOccurrences out, (w ∈ freeVarOccurrences (.var y) ∧ w ≠ x) ∨ w ∈ freeVarOccurrences s) ∧
              (∀ η : L.Env, L.eqM τ (L.eval hout η) (L.eval hr (L.updateEnv η x (hx.symm ▸ L.eval hs η)))) := by
          intro _
          cases hr
          rw [substTerm]
          by_cases hyx : y = x
          · subst hyx
            subst hx
            refine ⟨s, hs, Or.inr ⟨hns, Nat.le_refl _⟩, by simp [BetaEtaEq.refl],
              fun w hw => Or.inr hw, fun η => ?_⟩
            have h1 : L.eqM y.ty (L.eval (.var y) (L.updateEnv η y (L.eval hs η))) (L.eval hs η) := by
              simpa using L.eval_var y (L.updateEnv η y (L.eval hs η))
            exact L.eqM_symm _ h1
          · refine ⟨.var y, .var y, Or.inl (.var y), by simp [beq_false_of_ne hyx, BetaEtaEq.refl],
              fun w hw => Or.inl ⟨hw, by simp [freeVarOccurrences] at hw; subst hw; exact hyx⟩,
              fun η => ?_⟩
            refine L.eqM_trans _ (L.eval_var y η) ?_
            have h1 := L.eval_var y (L.updateEnv η x (hx.symm ▸ L.eval hs η))
            rw [L.updateEnv_of_ne η _ hyx] at h1
            exact L.eqM_symm _ h1
        refine ⟨hneut_case, fun hnorm => ?_⟩
        cases hnorm with
        | baseNeutral hnb => exact norm_of_neut hneut_case rfl hnb
      | app t u =>
        have hraw_t : rawSize t ≤ n := by simp [rawSize] at hrn; omega
        have hraw_u : rawSize u ≤ n := by simp [rawSize] at hrn; omega
        have hneut_case : IsLongBetaNeutral τ (.app t u) →
            ∃ (out : Term) (hout : HasType out τ),
              (IsLongBetaNeutral τ out ∨ (IsLongBetaNormal τ out ∧ tySize τ ≤ tySize σ)) ∧
              BetaEtaEq (substTerm (.app t u) x s) out ∧
              (∀ w ∈ freeVarOccurrences out, (w ∈ freeVarOccurrences (.app t u) ∧ w ≠ x) ∨ w ∈ freeVarOccurrences s) ∧
              (∀ η : L.Env, L.eqM τ (L.eval hout η) (L.eval hr (L.updateEnv η x (hx.symm ▸ L.eval hs η)))) := by
          intro hneut
          cases hneut with
          | @app _ _ α₁ _ hnt hnu =>
            cases hr with
            | @app _ _ α₂ _ ht hu =>
              have hα : Ty.arr α₁ τ = Ty.arr α₂ τ := neutral_hasType_eq hnt ht
              injection hα with hα_eq _
              subst hα_eq
              obtain ⟨t', ht', ht'_kind, ht'_be, ht'_fv, ht'_ev⟩ :=
                (ihn t hraw_t (.arr α₁ τ) ht).1 hnt
              obtain ⟨u', hu', hu'_norm, hu'_be, hu'_fv, hu'_ev⟩ :=
                (ihn u hraw_u α₁ hu).2 hnu
              rcases ht'_kind with ht'_neut | ⟨ht'_norm, ht'_sz⟩
              · refine ⟨.app t' u', .app ht' hu', Or.inl (.app ht'_neut hu'_norm), ?_, ?_, ?_⟩
                · rw [substTerm]
                  exact .app ht'_be hu'_be
                · intro w hw
                  simp only [freeVarOccurrences, List.mem_append] at hw ⊢
                  rcases hw with hwt | hwu
                  · rcases ht'_fv w hwt with ⟨h1, h2⟩ | h3
                    · exact Or.inl ⟨Or.inl h1, h2⟩
                    · exact Or.inr h3
                  · rcases hu'_fv w hwu with ⟨h1, h2⟩ | h3
                    · exact Or.inl ⟨Or.inr h1, h2⟩
                    · exact Or.inr h3
                · intro η
                  let η' := L.updateEnv η x (hx.symm ▸ L.eval hs η)
                  exact L.eqM_trans _ (L.eval_app ht' hu' η)
                    (L.eqM_trans _ (L.appM_congr (ht'_ev η) (hu'_ev η))
                      (L.eqM_symm _ (L.eval_app ht hu η')))
              · cases ht'_norm with
                | @lam z _ body hbody_norm =>
                  cases ht' with
                  | lam _ hbody_t =>
                    have hα_le_k : tySize z.ty ≤ k := by
                      simp [tySize] at ht'_sz hσ ⊢
                      omega
                    obtain ⟨out, hout, hout_norm, hout_be, hout_fv, hout_ev⟩ :=
                      (ihk z.ty hα_le_k u' hu' hu'_norm z rfl (rawSize body) body (Nat.le_refl _) τ hbody_t).2 hbody_norm
                    have hτ_le_σ : tySize τ ≤ tySize σ := by
                      simp [tySize] at ht'_sz ⊢
                      omega
                    refine ⟨out, hout, Or.inr ⟨hout_norm, hτ_le_σ⟩, ?_, ?_, ?_⟩
                    · rw [substTerm]
                      exact BetaEtaEq.trans (.app ht'_be hu'_be)
                        (BetaEtaEq.trans (.beta z body u') hout_be)
                    · intro w hw
                      rcases hout_fv w hw with ⟨hwb, hwz⟩ | hwu'
                      · have hwl : w ∈ freeVarOccurrences (.lam z body) := by
                          rw [freeVarOccurrences, List.mem_filter]
                          exact ⟨hwb, by simpa using hwz⟩
                        rcases ht'_fv w hwl with ⟨h1, h2⟩ | h3
                        · exact Or.inl ⟨List.mem_append_left _ h1, h2⟩
                        · exact Or.inr h3
                      · rcases hu'_fv w hwu' with ⟨h1, h2⟩ | h3
                        · exact Or.inl ⟨List.mem_append_right _ h1, h2⟩
                        · exact Or.inr h3
                    · intro η
                      let η' := L.updateEnv η x (hx.symm ▸ L.eval hs η)
                      have h1 := hout_ev η
                      have h2 := L.eqM_symm _ (L.eval_lam z hbody_t η (L.eval hu' η))
                      have h3 := L.appM_congr (ht'_ev η) (hu'_ev η)
                      have h4 := L.eqM_symm _ (L.eval_app ht hu η')
                      exact L.eqM_trans _ h1 (L.eqM_trans _ h2 (L.eqM_trans _ h3 h4))
        refine ⟨hneut_case, fun hnorm => ?_⟩
        cases hnorm with
        | baseNeutral hnb => exact norm_of_neut hneut_case rfl hnb
      | lam v body =>
        refine ⟨(by intro hneut; cases hneut), fun hnorm => ?_⟩
        cases hnorm with
        | baseNeutral hnb =>
          exact False.elim ((fun {γ} (h : IsLongBetaNeutral γ (.lam v body)) => by cases h) hnb)
        | @lam _ δ _ hbody_norm =>
          cases hr with
          | lam _ hbody_t =>
            have hraw_body : rawSize body ≤ n := by simp [rawSize] at hrn; omega
            rw [substTerm]
            by_cases hvx : v = x
            · subst hvx
              simp only [beq_self_eq_true, ↓reduceIte]
              refine ⟨.lam v body, .lam v hbody_t, .lam v hbody_norm, .refl _, ?_, ?_⟩
              · intro w hw
                rw [freeVarOccurrences, List.mem_filter] at hw
                exact Or.inl ⟨by rw [freeVarOccurrences, List.mem_filter]; exact hw, by simpa using hw.2⟩
              · intro η
                apply L.eval_congr_env (.lam v hbody_t)
                intro w hw
                rw [freeVarOccurrences, List.mem_filter] at hw
                have hwv : w ≠ v := by simpa using hw.2
                rw [L.updateEnv_of_ne η _ hwv]
                exact L.eqM_refl w.ty (η w)
            · have hbne : (v == x) = false := beq_false_of_ne hvx
              rw [hbne]
              dsimp only [ite_false]
              by_cases hvs : v ∈ freeVarOccurrences s
              · rw [if_pos hvs]
                let freshId := Nat.max (maxNamedId body) (Nat.max (maxNamedId s) (maxNamedId (.var x))) + 1
                let v' : Var := ⟨.named freshId, v.ty⟩
                have hv'_body : v' ∉ allVars body :=
                  named_not_mem_allVars (Nat.lt_succ_of_le (nat_le_max_left _ _))
                have hv'_s : v' ∉ allVars s :=
                  named_not_mem_allVars (Nat.lt_succ_of_le (Nat.le_trans (nat_le_max_left _ _) (nat_le_max_right _ _)))
                have hv'_x : v' ≠ x := by
                  have hnot : v' ∉ allVars (.var x) :=
                    named_not_mem_allVars (Nat.lt_succ_of_le (Nat.le_trans (nat_le_max_right _ _) (nat_le_max_right _ _)))
                  intro heq
                  exact hnot (by simp [allVars, heq])
                have hbody'_t : HasType (renameFreeVar body v v') δ := hasType_renameFreeVar hbody_t rfl
                have hbody'_norm : IsLongBetaNormal δ (renameFreeVar body v v') :=
                  (renameFreeVar_normal_neutral body v v' rfl δ).2 hbody_norm
                have hraw_body' : rawSize (renameFreeVar body v v') ≤ n := by
                  rw [renameFreeVar_rawSize]; exact hraw_body
                obtain ⟨out_b, hout_b, hout_b_norm, hout_b_be, hout_b_fv, hout_b_ev⟩ :=
                  (ihn (renameFreeVar body v v') hraw_body' δ hbody'_t).2 hbody'_norm
                refine ⟨.lam v' out_b, .lam v' hout_b, .lam v' hout_b_norm, .lam v' hout_b_be, ?_, ?_⟩
                · intro w hw
                  rw [freeVarOccurrences, List.mem_filter] at hw
                  have hwv' : w ≠ v' := by simpa using hw.2
                  rcases hout_b_fv w hw.1 with ⟨hwren, hwx⟩ | hws
                  · rcases fv_renameFreeVar hwren with rfl | ⟨hwb, hwv⟩
                    · exact (hwv' rfl).elim
                    · exact Or.inl ⟨by rw [freeVarOccurrences, List.mem_filter]; exact ⟨hwb, by simpa using hwv⟩, hwx⟩
                  · exact Or.inr hws
                · intro η
                  let η' := L.updateEnv η x (hx.symm ▸ L.eval hs η)
                  apply L.extensional
                  intro a
                  have hs_eq : L.eqM σ (L.eval hs (L.updateEnv η v' a)) (L.eval hs η) := by
                    apply L.eval_congr_env hs
                    intro w hw
                    have hwv' : w ≠ v' := fun heq => hv'_s (heq ▸ freeVarOccurrences_sub_allVars hw)
                    rw [L.updateEnv_of_ne η (x := v') a hwv']
                    exact L.eqM_refl w.ty (η w)
                  refine L.eqM_trans _ (L.eval_lam v' hout_b η a) ?_
                  refine L.eqM_trans _ (hout_b_ev (L.updateEnv η v' a)) ?_
                  refine L.eqM_trans _ ?_ (L.eqM_symm _ (L.eval_lam v hbody_t η' a))
                  apply eval_renameFreeVar L v (.named freshId) hbody_t hbody'_t hv'_body
                  · have hv'_x' : ({ name := VarName.named freshId, ty := v.ty } : Var) ≠ x := hv'_x
                    simp [v', LambdaModel.updateEnv, hv'_x', L.eqM_refl]
                  · intro w hw hwv
                    by_cases hwx : w = x
                    · subst hwx
                      cases hx
                      simpa [η', LambdaModel.updateEnv, hwv] using hs_eq
                    · have hwv' : w ≠ v' := fun heq => hv'_body (heq ▸ freeVarOccurrences_sub_allVars hw)
                      simp [η', LambdaModel.updateEnv, hwx, hwv', hwv, L.eqM_refl]
              · rw [if_neg hvs]
                obtain ⟨out_b, hout_b, hout_b_norm, hout_b_be, hout_b_fv, hout_b_ev⟩ :=
                  (ihn body hraw_body δ hbody_t).2 hbody_norm
                refine ⟨.lam v out_b, .lam v hout_b, .lam v hout_b_norm, .lam v hout_b_be, ?_, ?_⟩
                · intro w hw
                  rw [freeVarOccurrences, List.mem_filter] at hw
                  have hwv : w ≠ v := by simpa using hw.2
                  rcases hout_b_fv w hw.1 with ⟨hwb, hwx⟩ | hws
                  · exact Or.inl ⟨by rw [freeVarOccurrences, List.mem_filter]; exact ⟨hwb, by simpa using hwv⟩, hwx⟩
                  · exact Or.inr hws
                · intro η
                  let η' := L.updateEnv η x (hx.symm ▸ L.eval hs η)
                  apply L.extensional
                  intro a
                  have hs_eq : L.eqM σ (L.eval hs (L.updateEnv η v a)) (L.eval hs η) := by
                    apply L.eval_congr_env hs
                    intro w hw
                    have hwv : w ≠ v := fun heq => hvs (heq ▸ hw)
                    rw [L.updateEnv_of_ne η a hwv]
                    exact L.eqM_refl w.ty (η w)
                  refine L.eqM_trans _ (L.eval_lam v hout_b η a) ?_
                  refine L.eqM_trans _ (hout_b_ev (L.updateEnv η v a)) ?_
                  refine L.eqM_trans _ ?_ (L.eqM_symm _ (L.eval_lam v hbody_t η' a))
                  apply L.eval_congr_env hbody_t
                  intro w _
                  by_cases hwv : w = v
                  · subst hwv
                    simp [LambdaModel.updateEnv, hvx, L.eqM_refl]
                  · by_cases hwx : w = x
                    · subst hwx
                      cases hx
                      simpa [η', LambdaModel.updateEnv, hwv] using hs_eq
                    · simp [η', LambdaModel.updateEnv, hwx, hwv, L.eqM_refl]

private theorem normalize_spec (L : LambdaModel.{u}) {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    ∃ (rStar : Term) (htStar : HasType rStar ρ),
      IsLongBetaNormal ρ rStar ∧
      BetaEtaEq r rStar ∧
      (∀ w ∈ freeVarOccurrences rStar, w ∈ freeVarOccurrences r) ∧
      (∀ η : L.Env, L.eqM ρ (L.eval ht η) (L.eval htStar η)) := by
  induction ht with
  | var x =>
    exact etaExpand_spec L x.ty (.var x) (.var x) (.var x)
  | @lam x body σ hbody ih =>
    obtain ⟨bStar, hbStar, hbNorm, hbBe, hbFv, hbEv⟩ := ih
    refine ⟨.lam x bStar, .lam x hbStar, .lam x hbNorm, .lam x hbBe, ?_, ?_⟩
    · intro w hw
      rw [freeVarOccurrences, List.mem_filter] at hw ⊢
      exact ⟨hbFv w hw.1, hw.2⟩
    · intro η
      apply L.extensional
      intro a
      exact L.eqM_trans _ (L.eval_lam x hbody η a)
        (L.eqM_trans _ (hbEv (L.updateEnv η x a)) (L.eqM_symm _ (L.eval_lam x hbStar η a)))
  | @app t u σ τ ht hu iht ihu =>
    obtain ⟨tStar, htStar, htNorm, htBe, htFv, htEv⟩ := iht
    obtain ⟨uStar, huStar, huNorm, huBe, huFv, huEv⟩ := ihu
    cases htNorm with
    | @lam z _ body hbodyNorm =>
      cases htStar with
      | lam _ hbodyT =>
        obtain ⟨out, hout, houtNorm, houtBe, houtFv, houtEv⟩ :=
          (hsubst_all L (tySize z.ty) z.ty (Nat.le_refl _) uStar huStar huNorm z rfl
            (rawSize body) body (Nat.le_refl _) τ hbodyT).2 hbodyNorm
        refine ⟨out, hout, houtNorm, ?_, ?_, ?_⟩
        · exact BetaEtaEq.trans (.app htBe huBe)
            (BetaEtaEq.trans (.beta z body uStar) houtBe)
        · intro w hw
          rcases houtFv w hw with ⟨hwb, hwz⟩ | hwu
          · exact List.mem_append_left _
              (htFv w (by rw [freeVarOccurrences, List.mem_filter]; exact ⟨hwb, by simpa using hwz⟩))
          · exact List.mem_append_right _ (huFv w hwu)
        · intro η
          have h1 := L.eval_app ht hu η
          have h2 := L.appM_congr (htEv η) (huEv η)
          have h3 := L.eval_lam z hbodyT η (L.eval huStar η)
          have h4 := L.eqM_symm _ (houtEv η)
          exact L.eqM_trans _ h1 (L.eqM_trans _ h2 (L.eqM_trans _ h3 h4))

/-! ## Properties of `alphaRename` and `AlphaEq` (typing, normal form, closedness, semantics) -/

private theorem hasType_nameBindings (k : Index) :
    ∀ (scope : List (Var × Index)) (p : Index) (r : Term) (ρ : Ty),
      HasType r ρ →
      HasType (nameBindings k p (abstractBindings scope p r)) ρ := by
  intro scope p r
  induction r generalizing scope p with
  | var v =>
    intro ρ ht
    cases ht
    simp only [abstractBindings]
    cases hbp : binderPath v scope with
    | none =>
      simp only [nameBindings]
      exact HasType.var v
    | some q =>
      simp only [nameBindings]
      exact HasType.var (indexedVar v.ty (k ++ q))
  | app t u iht ihu =>
    intro ρ ht
    cases ht with
    | app ht_t ht_u =>
      simp only [abstractBindings, nameBindings]
      exact HasType.app (iht scope (p ++ zeroIdx) _ ht_t) (ihu scope (p ++ oneIdx) _ ht_u)
  | lam x body ih =>
    intro ρ ht
    cases ht with
    | lam _ ht_body =>
      simp only [abstractBindings, nameBindings]
      exact HasType.lam (indexedVar x.ty (k ++ p)) (ih ((x, p) :: scope) (p ++ zeroIdx) _ ht_body)

private theorem hasType_alphaRename (k : Index) {r : Term} {ρ : Ty} (ht : HasType r ρ) :
    HasType (alphaRename k r) ρ :=
  hasType_nameBindings k [] [] r ρ ht

private theorem normal_neutral_nameBindings (k : Index) :
    ∀ (r : Term) (scope : List (Var × Index)) (p : Index) (ρ : Ty),
      (IsLongBetaNeutral ρ r →
        IsLongBetaNeutral ρ (nameBindings k p (abstractBindings scope p r))) ∧
      (IsLongBetaNormal ρ r →
        IsLongBetaNormal ρ (nameBindings k p (abstractBindings scope p r))) := by
  intro r
  induction r with
  | var v =>
    intro scope p ρ
    have hn : IsLongBetaNeutral ρ (.var v) →
        IsLongBetaNeutral ρ (nameBindings k p (abstractBindings scope p (.var v))) := by
      intro h
      cases h
      simp only [abstractBindings]
      cases binderPath v scope with
      | none => exact .var v
      | some q => exact .var (indexedVar v.ty (k ++ q))
    refine ⟨hn, fun h => ?_⟩
    cases h with
    | baseNeutral hnb => exact .baseNeutral (hn hnb)
  | app t u iht ihu =>
    intro scope p ρ
    have hn : IsLongBetaNeutral ρ (.app t u) →
        IsLongBetaNeutral ρ (nameBindings k p (abstractBindings scope p (.app t u))) := by
      intro h
      cases h with
      | @app _ _ σ _ hnt hnu =>
        simp only [abstractBindings, nameBindings]
        exact .app ((iht scope (p ++ zeroIdx) (.arr σ ρ)).1 hnt)
                   ((ihu scope (p ++ oneIdx) σ).2 hnu)
    refine ⟨hn, fun h => ?_⟩
    cases h with
    | baseNeutral hnb => exact .baseNeutral (hn hnb)
  | lam x body ih =>
    intro scope p ρ
    refine ⟨(by intro h; cases h), fun h => ?_⟩
    cases h with
    | baseNeutral hnb =>
      exact False.elim ((fun {γ} (h : IsLongBetaNeutral γ (.lam x body)) => by cases h) hnb)
    | @lam _ σ _ hbody =>
      simp only [abstractBindings, nameBindings]
      exact .lam (indexedVar x.ty (k ++ p)) ((ih ((x, p) :: scope) (p ++ zeroIdx) σ).2 hbody)

private theorem isLongBetaNormal_alphaRename (k : Index) {r : Term} {ρ : Ty}
    (hn : IsLongBetaNormal ρ r) : IsLongBetaNormal ρ (alphaRename k r) :=
  (normal_neutral_nameBindings k r [] [] ρ).2 hn

private theorem binderPath_mem {v : Var} {scope : List (Var × Index)}
    (h : binderPath v scope = none) : ∀ p, (v, p) ∉ scope := by
  induction scope with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨x, q⟩
    simp only [binderPath] at h
    by_cases hvx : v = x
    · rw [if_pos hvx] at h; cases h
    · rw [if_neg hvx] at h
      intro p hm
      cases hm with
      | head => exact hvx rfl
      | tail _ htl => exact ih h p htl

private theorem binderPath_some_of_mem {v : Var} {scope : List (Var × Index)}
    (h : ∃ p, (v, p) ∈ scope) : ∃ q, binderPath v scope = some q := by
  induction scope with
  | nil => rcases h with ⟨_, hm⟩; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨x, q⟩
    simp only [binderPath]
    by_cases hvx : v = x
    · rw [if_pos hvx]; exact ⟨q, rfl⟩
    · rw [if_neg hvx]
      apply ih
      rcases h with ⟨p, hm⟩
      cases hm with
      | head => exact (hvx rfl).elim
      | tail _ htl => exact ⟨p, htl⟩

private theorem fv_nameBindings_closed' (k : Index) :
    ∀ (r : Term) (scope : List (Var × Index)) (p : Index) (w : Var),
      w ∈ freeVarOccurrences (nameBindings k p (abstractBindings scope p r)) →
      (∃ v ∈ freeVarOccurrences r, ∀ q, (v, q) ∉ scope) ∨
      (∃ v q, (v, q) ∈ scope ∧ w = indexedVar v.ty (k ++ q)) := by
  intro r
  induction r with
  | var v =>
    intro scope p w hw
    simp only [abstractBindings] at hw
    cases hbp : binderPath v scope with
    | none =>
      exact Or.inl ⟨v, by simp [freeVarOccurrences], binderPath_mem hbp⟩
    | some q =>
      rw [hbp] at hw
      simp only [nameBindings, freeVarOccurrences, List.mem_singleton] at hw
      have hmem : (v, q) ∈ scope := by
        clear hw
        induction scope with
        | nil => simp [binderPath] at hbp
        | cons hd tl ih =>
          rcases hd with ⟨x, q'⟩
          simp only [binderPath] at hbp
          by_cases hvx : v = x
          · subst hvx; rw [if_pos rfl] at hbp; injection hbp with hq; subst hq; exact List.Mem.head _
          · rw [if_neg hvx] at hbp; exact List.Mem.tail _ (ih hbp)
      exact Or.inr ⟨v, q, hmem, hw⟩
  | app t u iht ihu =>
    intro scope p w hw
    simp only [abstractBindings, nameBindings, freeVarOccurrences, List.mem_append] at hw
    cases hw with
    | inl hwt =>
      rcases iht scope (p ++ zeroIdx) w hwt with ⟨v, hv, hsc⟩ | h2
      · exact Or.inl ⟨v, List.mem_append_left _ hv, hsc⟩
      · exact Or.inr h2
    | inr hwu =>
      rcases ihu scope (p ++ oneIdx) w hwu with ⟨v, hv, hsc⟩ | h2
      · exact Or.inl ⟨v, List.mem_append_right _ hv, hsc⟩
      · exact Or.inr h2
  | lam x body ih =>
    intro scope p w hw
    simp only [abstractBindings, nameBindings] at hw
    rw [freeVarOccurrences, List.mem_filter] at hw
    have hwne : w ≠ indexedVar x.ty (k ++ p) := by simpa using hw.2
    rcases ih ((x, p) :: scope) (p ++ zeroIdx) w hw.1 with ⟨v, hv, hsc⟩ | ⟨v, q, hmem, hweq⟩
    · refine Or.inl ⟨v, ?_, fun q hm => hsc q (List.Mem.tail _ hm)⟩
      rw [freeVarOccurrences, List.mem_filter]
      refine ⟨hv, ?_⟩
      have hvx : v ≠ x := fun heq => hsc p (heq ▸ List.Mem.head _)
      simpa using hvx
    · cases hmem with
      | head => exact (hwne hweq).elim
      | tail _ htl => exact Or.inr ⟨v, q, htl, hweq⟩

private theorem isClosed_alphaRename (k : Index) {r : Term} (hc : IsClosed r) :
    IsClosed (alphaRename k r) := by
  unfold IsClosed freeVars at *
  cases h : (freeVarOccurrences (alphaRename k r)).eraseDups with
  | nil => rfl
  | cons w ws =>
    have hw_ed : w ∈ (freeVarOccurrences (alphaRename k r)).eraseDups := by rw [h]; exact List.Mem.head _
    have hw : w ∈ freeVarOccurrences (alphaRename k r) := List.mem_eraseDups.1 hw_ed
    rcases fv_nameBindings_closed' k r [] [] w hw with ⟨v, hv, _⟩ | ⟨_, _, hmem, _⟩
    · have hv_ed : v ∈ (freeVarOccurrences r).eraseDups := List.mem_eraseDups.2 hv
      rw [hc] at hv_ed
      cases hv_ed
    · cases hmem

private theorem hasType_eq_of_abstractBindings :
    ∀ (r s : Term) (sc₁ sc₂ : List (Var × Index)) (p : Index) {ρ₁ ρ₂ : Ty},
      HasType r ρ₁ → HasType s ρ₂ →
      abstractBindings sc₁ p r = abstractBindings sc₂ p s →
      ρ₁ = ρ₂ := by
  intro r
  induction r with
  | var w₁ =>
    intro s sc₁ sc₂ p ρ₁ ρ₂ h₁ h₂ hab
    cases s with
    | var w₂ =>
      cases h₁; cases h₂
      simp only [abstractBindings] at hab
      cases e1 : binderPath w₁ sc₁ <;> cases e2 : binderPath w₂ sc₂ <;> rw [e1, e2] at hab
      · injection hab with hw; subst hw; rfl
      · cases hab
      · cases hab
      · injection hab with hty _
    | app _ _ =>
      simp only [abstractBindings] at hab
      cases e1 : binderPath w₁ sc₁ <;> rw [e1] at hab <;> cases hab
    | lam _ _ =>
      simp only [abstractBindings] at hab
      cases e1 : binderPath w₁ sc₁ <;> rw [e1] at hab <;> cases hab
  | app a₁ b₁ iha _ =>
    intro s sc₁ sc₂ p ρ₁ ρ₂ h₁ h₂ hab
    cases s with
    | var w₂ =>
      simp only [abstractBindings] at hab
      cases e2 : binderPath w₂ sc₂ <;> rw [e2] at hab <;> cases hab
    | lam _ _ => simp only [abstractBindings] at hab; cases hab
    | app a₂ b₂ =>
      simp only [abstractBindings] at hab
      injection hab with ha _
      cases h₁ with | app ha₁ _ =>
      cases h₂ with | app ha₂ _ =>
      have h := iha a₂ sc₁ sc₂ (p ++ zeroIdx) ha₁ ha₂ ha
      injection h with _ hcod
  | lam x₁ b₁ ihb =>
    intro s sc₁ sc₂ p ρ₁ ρ₂ h₁ h₂ hab
    cases s with
    | var w₂ =>
      simp only [abstractBindings] at hab
      cases e2 : binderPath w₂ sc₂ <;> rw [e2] at hab <;> cases hab
    | app _ _ => simp only [abstractBindings] at hab; cases hab
    | lam x₂ b₂ =>
      simp only [abstractBindings] at hab
      injection hab with htx hb
      cases h₁ with | lam _ hb₁ =>
      cases h₂ with | lam _ hb₂ =>
      rw [htx, ihb b₂ ((x₁, p) :: sc₁) ((x₂, p) :: sc₂) (p ++ zeroIdx) hb₁ hb₂ hb]

private theorem eval_alphaEq_gen (L : LambdaModel.{u}) :
    ∀ (r s : Term) (sc₁ sc₂ : List (Var × Index)) (p : Index) {ρ₁ ρ₂ : Ty}
      (hr : HasType r ρ₁) (hs : HasType s ρ₂) (hρ : ρ₁ = ρ₂),
      abstractBindings sc₁ p r = abstractBindings sc₂ p s →
      (∀ v q, binderPath v sc₁ = some q → q.length < p.length) →
      (∀ v q, binderPath v sc₂ = some q → q.length < p.length) →
      ∀ (η₁ η₂ : L.Env),
        (∀ v₁ v₂ q, binderPath v₁ sc₁ = some q → binderPath v₂ sc₂ = some q →
          ∀ (hty : v₁.ty = v₂.ty), L.eqM v₁.ty (η₁ v₁) (hty ▸ η₂ v₂)) →
        (∀ v, binderPath v sc₁ = none → binderPath v sc₂ = none → L.eqM v.ty (η₁ v) (η₂ v)) →
        L.eqM ρ₁ (L.eval hr η₁) (hρ ▸ L.eval hs η₂) := by
  intro r
  induction r with
  | var v₁ =>
    intro s sc₁ sc₂ p ρ₁ ρ₂ hr hs hρ hab _ _ η₁ η₂ hbound hfree
    cases s with
    | var v₂ =>
      cases hr
      cases hs
      simp only [abstractBindings] at hab
      cases h1 : binderPath v₁ sc₁ <;> cases h2 : binderPath v₂ sc₂ <;> rw [h1, h2] at hab
      · injection hab with hv
        subst hv
        exact L.eqM_trans _ (L.eval_var v₁ η₁)
          (L.eqM_trans _ (hfree v₁ h1 h2) (L.eqM_symm _ (L.eval_var v₁ η₂)))
      · cases hab
      · cases hab
      · injection hab with hty hq
        subst hq
        have hvv := hbound v₁ v₂ _ h1 h2 hty
        have he1 := L.eval_var v₁ η₁
        have he2 := L.eval_var v₂ η₂
        rcases v₁ with ⟨vn₁, vt₁⟩
        rcases v₂ with ⟨vn₂, vt₂⟩
        dsimp only at hty hρ
        subst hty
        exact L.eqM_trans _ he1 (L.eqM_trans _ hvv (L.eqM_symm _ he2))
    | app _ _ =>
      simp only [abstractBindings] at hab
      cases h1 : binderPath v₁ sc₁ <;> rw [h1] at hab <;> cases hab
    | lam _ _ =>
      simp only [abstractBindings] at hab
      cases h1 : binderPath v₁ sc₁ <;> rw [h1] at hab <;> cases hab
  | app t₁ u₁ iht ihu =>
    intro s sc₁ sc₂ p ρ₁ ρ₂ hr hs hρ hab hlen₁ hlen₂ η₁ η₂ hbound hfree
    cases s with
    | var v₂ =>
      simp only [abstractBindings] at hab
      cases h2 : binderPath v₂ sc₂ <;> rw [h2] at hab <;> cases hab
    | lam _ _ =>
      simp only [abstractBindings] at hab
      cases hab
    | app t₂ u₂ =>
      subst hρ
      simp only [abstractBindings] at hab
      injection hab with hab_t hab_u
      cases hr with
      | @app _ _ σ₁ _ ht₁ hu₁ =>
        cases hs with
        | @app _ _ σ₂ _ ht₂ hu₂ =>
          have hσ : σ₁ = σ₂ := hasType_eq_of_abstractBindings u₁ u₂ sc₁ sc₂ (p ++ oneIdx) hu₁ hu₂ hab_u
          subst hσ
          have hlen₁0 : ∀ v q, binderPath v sc₁ = some q → q.length < (p ++ zeroIdx).length :=
            fun v q h => by have := hlen₁ v q h; simp [zeroIdx]; omega
          have hlen₂0 : ∀ v q, binderPath v sc₂ = some q → q.length < (p ++ zeroIdx).length :=
            fun v q h => by have := hlen₂ v q h; simp [zeroIdx]; omega
          have hlen₁1 : ∀ v q, binderPath v sc₁ = some q → q.length < (p ++ oneIdx).length :=
            fun v q h => by have := hlen₁ v q h; simp [oneIdx]; omega
          have hlen₂1 : ∀ v q, binderPath v sc₂ = some q → q.length < (p ++ oneIdx).length :=
            fun v q h => by have := hlen₂ v q h; simp [oneIdx]; omega
          have heq_t := iht t₂ sc₁ sc₂ (p ++ zeroIdx) ht₁ ht₂ rfl hab_t hlen₁0 hlen₂0 η₁ η₂ hbound hfree
          have heq_u := ihu u₂ sc₁ sc₂ (p ++ oneIdx) hu₁ hu₂ rfl hab_u hlen₁1 hlen₂1 η₁ η₂ hbound hfree
          exact L.eqM_trans _ (L.eval_app ht₁ hu₁ η₁)
            (L.eqM_trans _ (L.appM_congr heq_t heq_u) (L.eqM_symm _ (L.eval_app ht₂ hu₂ η₂)))
  | lam x₁ b₁ ih =>
    intro s sc₁ sc₂ p ρ₁ ρ₂ hr hs hρ hab hlen₁ hlen₂ η₁ η₂ hbound hfree
    cases s with
    | var v₂ =>
      simp only [abstractBindings] at hab
      cases h2 : binderPath v₂ sc₂ <;> rw [h2] at hab <;> cases hab
    | app _ _ =>
      simp only [abstractBindings] at hab
      cases hab
    | lam x₂ b₂ =>
      simp only [abstractBindings] at hab
      injection hab with htx hab_b
      cases hr with
      | @lam _ _ δ₁ hb₁ =>
        cases hs with
        | @lam _ _ δ₂ hb₂ =>
          injection hρ with hσ hδ
          subst hδ
          rcases x₁ with ⟨xn₁, xt₁⟩
          rcases x₂ with ⟨xn₂, xt₂⟩
          dsimp only at hσ htx
          subst hσ
          let x₁ : Var := ⟨xn₁, xt₁⟩
          let x₂ : Var := ⟨xn₂, xt₁⟩
          apply L.extensional
          intro a
          refine L.eqM_trans _ (L.eval_lam x₁ hb₁ η₁ a) ?_
          refine L.eqM_trans _
            (ih b₂ ((x₁, p) :: sc₁) ((x₂, p) :: sc₂) (p ++ zeroIdx) hb₁ hb₂ rfl hab_b ?_ ?_
              (L.updateEnv η₁ x₁ a) (L.updateEnv η₂ x₂ a) ?_ ?_)
            (L.eqM_symm _ (L.eval_lam x₂ hb₂ η₂ a))
          · intro v q h
            simp only [binderPath] at h
            by_cases hv : v = x₁
            · rw [if_pos hv] at h; injection h with hq; subst hq; simp [zeroIdx]
            · rw [if_neg hv] at h; have := hlen₁ v q h; simp [zeroIdx]; omega
          · intro v q h
            simp only [binderPath] at h
            by_cases hv : v = x₂
            · rw [if_pos hv] at h; injection h with hq; subst hq; simp [zeroIdx]
            · rw [if_neg hv] at h; have := hlen₂ v q h; simp [zeroIdx]; omega
          · intro v₁ v₂ q h1 h2 hty
            simp only [binderPath] at h1 h2
            by_cases hv₁ : v₁ = x₁ <;> by_cases hv₂ : v₂ = x₂
            · subst hv₁; subst hv₂
              rw [L.updateEnv_self, L.updateEnv_self]
              cases hty
              exact L.eqM_refl x₁.ty a
            · rw [if_pos hv₁] at h1; injection h1 with hq; subst hq
              rw [if_neg hv₂] at h2
              have := hlen₂ v₂ p h2
              omega
            · rw [if_neg hv₁] at h1
              rw [if_pos hv₂] at h2; injection h2 with hq; subst hq
              have := hlen₁ v₁ p h1
              omega
            · rw [if_neg hv₁] at h1
              rw [if_neg hv₂] at h2
              rw [L.updateEnv_of_ne _ _ hv₁, L.updateEnv_of_ne _ _ hv₂]
              exact hbound v₁ v₂ q h1 h2 hty
          · intro v h1 h2
            simp only [binderPath] at h1 h2
            by_cases hv₁ : v = x₁
            · rw [if_pos hv₁] at h1; cases h1
            · by_cases hv₂ : v = x₂
              · rw [if_pos hv₂] at h2; cases h2
              · rw [if_neg hv₁] at h1; rw [if_neg hv₂] at h2
                rw [L.updateEnv_of_ne _ _ hv₁, L.updateEnv_of_ne _ _ hv₂]
                exact hfree v h1 h2

/-! ## Proof of `BergerSchwichtenberg1991V2.theorem_1` -/

private theorem f_extract_congr (M : AdmissibleModel.{u}) {f g : M.Dom M.tyF}
    (h : M.eqM M.tyF f g) : M.eqM .base (M.f_extract f) (M.f_extract g) :=
  M.appM_congr (M.eqM_refl _ M.extract) (M.appM_congr (M.eqM_refl _ M.funOp) h)

theorem solution (M : AdmissibleModel.{u}) :
    (∀ (ρ : Ty) (a : M.Dom ρ),
      M.IsLambdaDefinable ρ a →
      ∃ (t : Term) (ht : HasType t ρ),
        M.IsPeResult ρ a t ∧ IsClosed t ∧ IsLongBetaNormal ρ t ∧
          ∀ η : M.Env, M.eqM ρ (M.eval ht η) a) ∧
    (∀ (ρ : Ty) (r : Term) (ht : HasType r ρ) (θ : Substitution),
      IsWellTypedSubst θ →
      ∃ rStar : Term,
        HasType rStar ρ ∧ IsLongBetaNormal ρ rStar ∧ BetaEtaEq r rStar ∧
        ∃ t : Term,
          M.IsPeResult ρ (M.eval ht (M.etaSubst θ)) t ∧
          AlphaEq t (applySubst θ rStar)) ∧
    (∀ {ρ : Ty} {r s : Term} (hr : HasType r ρ) (hs : HasType s ρ),
      M.ModelsEq hr hs → BetaEtaEq r s) := by
  have hpart2 :
      ∀ (ρ : Ty) (r : Term) (ht : HasType r ρ) (θ : Substitution),
        IsWellTypedSubst θ →
        ∃ rStar : Term,
          HasType rStar ρ ∧ IsLongBetaNormal ρ rStar ∧ BetaEtaEq r rStar ∧
          ∃ t : Term,
            M.IsPeResult ρ (M.eval ht (M.etaSubst θ)) t ∧
            AlphaEq t (applySubst θ rStar) := by
    intro ρ r ht θ hθ
    obtain ⟨rStar, htStar, hnormStar, hbe, _, hev⟩ := normalize_spec M.toLambdaModel ht
    let u := applySubst θ rStar
    let t := EXTRACT (EMB u)
    have hu_t : HasType u ρ := hasType_applySubst htStar hθ
    have ht_t : HasType t ρ := hasType_alphaRename (canonicalFreshIndex (EMB u)) hu_t
    have hpe : M.IsPeResult ρ (M.eval ht (M.etaSubst θ)) t := by
      refine ⟨ht_t, ?_⟩
      have h1 := (lemma_4 M).1 u
      have h2 := f_extract_congr M ((lemma_5 M θ htStar hnormStar hθ).1)
      have h3 := M.inverse_spec ρ (M.eval htStar (M.etaSubst θ))
      have h4 := M.appM_congr (M.eqM_refl _ (M.inverse ρ)) (hev (M.etaSubst θ))
      exact M.eqM_symm _ (M.eqM_trans _ h4 (M.eqM_trans _ h3 (M.eqM_trans _ h2 h1)))
    exact ⟨rStar, htStar, hnormStar, hbe, t, hpe, lemma_2.2.1 u⟩
  have hpart3 :
      ∀ {ρ : Ty} {r s : Term} (hr : HasType r ρ) (hs : HasType s ρ),
        M.ModelsEq hr hs → BetaEtaEq r s := by
    intro ρ r s hr hs hmod
    have hid_wt : IsWellTypedSubst idSubst := fun x => HasType.var x
    obtain ⟨rStar, _, _, hbe_r, tr, hpe_r, hα_r⟩ := hpart2 ρ r hr idSubst hid_wt
    obtain ⟨sStar, _, _, hbe_s, ts, hpe_s, hα_s⟩ := hpart2 ρ s hs idSubst hid_wt
    rw [applySubst_idSubst] at hα_r hα_s
    have hcode_eq : M.eqM .base (M.codeTerm tr) (M.codeTerm ts) :=
      M.eqM_trans _ hpe_r.2
        (M.eqM_trans _
          (M.appM_congr (M.eqM_refl _ (M.inverse ρ)) (hmod (M.etaSubst idSubst)))
          (M.eqM_symm _ hpe_s.2))
    have hemb : EMB tr = EMB ts := M.law_code_inj tr ts hcode_eq
    have hα_tr_ts : AlphaEq tr ts := (lemma_2.1 tr ts).2 hemb
    have hα_stars : AlphaEq rStar sStar := by
      unfold AlphaEq at hα_r hα_s hα_tr_ts ⊢
      exact hα_r.symm.trans (hα_tr_ts.trans hα_s)
    exact BetaEtaEq.trans hbe_r (BetaEtaEq.trans (.of_alpha hα_stars) (.symm hbe_s))
  have hpart1 :
      ∀ (ρ : Ty) (a : M.Dom ρ),
        M.IsLambdaDefinable ρ a →
        ∃ (t : Term) (ht : HasType t ρ),
          M.IsPeResult ρ a t ∧ IsClosed t ∧ IsLongBetaNormal ρ t ∧
            ∀ η : M.Env, M.eqM ρ (M.eval ht η) a := by
    intro ρ a ⟨r, hr, hclosed_r, hval⟩
    obtain ⟨rStar, htStar, hnormStar, _, hfv_sub, hev_star⟩ := normalize_spec M.toLambdaModel hr
    have hclosed_star : IsClosed rStar := isClosed_of_fv_sub hfv_sub hclosed_r
    let t := EXTRACT (EMB rStar)
    have ht_t : HasType t ρ := hasType_alphaRename (canonicalFreshIndex (EMB rStar)) htStar
    have hclosed_t : IsClosed t := isClosed_alphaRename _ hclosed_star
    have hnorm_t : IsLongBetaNormal ρ t := isLongBetaNormal_alphaRename _ hnormStar
    have hid_wt : IsWellTypedSubst idSubst := fun x => HasType.var x
    have hstar_eq_a : ∀ η : M.Env, M.eqM ρ (M.eval htStar η) a := fun η =>
      M.eqM_trans _ (M.eval_closed htStar hclosed_star η M.defaultEnv)
        (M.eqM_trans _ (M.eqM_symm _ (hev_star M.defaultEnv)) hval)
    have hpe : M.IsPeResult ρ a t := by
      refine ⟨ht_t, ?_⟩
      have h1 := (lemma_4 M).1 rStar
      have h5 := (lemma_5 M idSubst htStar hnormStar hid_wt).1
      rw [applySubst_idSubst] at h5
      have h2 := f_extract_congr M h5
      have h3 := M.inverse_spec ρ (M.eval htStar (M.etaSubst idSubst))
      have h4 := M.appM_congr (M.eqM_refl _ (M.inverse ρ)) (M.eqM_symm _ (hstar_eq_a (M.etaSubst idSubst)))
      exact M.eqM_symm _ (M.eqM_trans _ h4 (M.eqM_trans _ h3 (M.eqM_trans _ h2 h1)))
    have hα_t : AlphaEq t rStar := lemma_2.2.1 rStar
    refine ⟨t, ht_t, hpe, hclosed_t, hnorm_t, fun η => ?_⟩
    have hev_t_star : M.eqM ρ (M.eval ht_t η) (M.eval htStar η) :=
      eval_alphaEq_gen M.toLambdaModel t rStar [] [] [] ht_t htStar rfl hα_t
        (fun _ _ h => by simp [binderPath] at h)
        (fun _ _ h => by simp [binderPath] at h)
        η η
        (fun _ _ _ h1 => by simp [binderPath] at h1)
        (fun v _ _ => M.eqM_refl v.ty (η v))
    exact M.eqM_trans _ hev_t_star (hstar_eq_a η)
  exact ⟨hpart1, hpart2, hpart3⟩
