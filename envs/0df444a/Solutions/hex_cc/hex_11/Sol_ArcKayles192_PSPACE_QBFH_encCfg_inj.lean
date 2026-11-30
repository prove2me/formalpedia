-- Prove2me | solution 1 for ArcKayles192.PSPACE.QBFH.encCfg_inj
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:24:44.737802+00:00
-- url     : https://prove2.me/submissions/d1c3b12a-0102-444d-8356-21185c52e88d

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_count (B j : ℕ) (hj : j ≤ B) : (ucode B j).count true = j := by
  simp [ucode, List.count_replicate, Nat.min_eq_left hj]

theorem ucode_inj {B j j' : ℕ} (hj : j ≤ B) (hj' : j' ≤ B) (h : ucode B j = ucode B j') :
    j = j' := by
  rw [← ucode_count B j hj, ← ucode_count B j' hj', h]

theorem flatMap_inj_of_length {α β : Type*} (f g : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) (hg : ∀ a, (g a).length = c) :
    ∀ (l : List α), l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h a ha
    simp only [List.flatMap_cons] at h
    have h2 := List.append_inj h (by rw [hf, hg])
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h2.1
    · exact ih h2.2 a ha

theorem symCard_le_width (M : FinTM2) (k : M.K) : symCard M k ≤ width M := by
  have : symCard M k ≤ ∑ k, symCard M k :=
    Finset.single_le_sum (f := fun k => symCard M k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold width; omega

theorem labIdx_le (M : FinTM2) (l : Option M.Λ) : labIdx M l ≤ width M := by
  cases l with
  | none => simp [labIdx]
  | some l =>
    simp only [labIdx]
    have := (Fintype.equivFin M.Λ l).isLt
    unfold width; omega

theorem labIdx_inj (M : FinTM2) {l l' : Option M.Λ} (h : labIdx M l = labIdx M l') : l = l' := by
  cases l <;> cases l' <;> simp_all [labIdx]
  exact (Fintype.equivFin M.Λ).injective (Fin.ext h)

theorem stIdx_le (M : FinTM2) (v : M.σ) : stIdx M v ≤ width M := by
  simp only [stIdx]
  have := (Fintype.equivFin M.σ v).isLt
  unfold width; omega

theorem stIdx_inj (M : FinTM2) {v v' : M.σ} (h : stIdx M v = stIdx M v') : v = v' := by
  simp only [stIdx] at h
  exact (Fintype.equivFin M.σ).injective (Fin.ext h)

theorem symIdx_spec (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) (γ : M.Γ k)
    (hγ : γ ∈ Sym M k) : 1 ≤ symIdx M k γ ∧ symIdx M k γ ≤ symCard M k := by
  classical
  unfold symIdx symCard
  rw [dif_pos ⟨hfin, hγ⟩, dif_pos hfin]
  have := ((@Fintype.equivFin _ hfin.fintype) ⟨γ, hγ⟩).isLt
  constructor <;> omega

theorem symIdx_inj (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) {γ γ' : M.Γ k}
    (hγ : γ ∈ Sym M k) (hγ' : γ' ∈ Sym M k) (h : symIdx M k γ = symIdx M k γ') : γ = γ' := by
  classical
  unfold symIdx at h
  rw [dif_pos ⟨hfin, hγ⟩, dif_pos ⟨hfin, hγ'⟩] at h
  have h2 := (@Fintype.equivFin _ hfin.fintype).injective
    (a₁ := ⟨γ, hγ⟩) (a₂ := ⟨γ', hγ'⟩) (Fin.ext (by omega))
  exact congrArg Subtype.val h2

theorem cellIdx_le (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) (o : Option (M.Γ k))
    (ho : ∀ γ ∈ o, γ ∈ Sym M k) : cellIdx M k o ≤ width M := by
  cases o with
  | none => simp [cellIdx]
  | some γ =>
    simp only [cellIdx]
    exact (symIdx_spec M k hfin γ (ho γ rfl)).2.trans (symCard_le_width M k)

theorem cellIdx_inj (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) {o o' : Option (M.Γ k)}
    (ho : ∀ γ ∈ o, γ ∈ Sym M k) (ho' : ∀ γ ∈ o', γ ∈ Sym M k)
    (h : cellIdx M k o = cellIdx M k o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some γ' =>
      simp only [cellIdx] at h
      have := (symIdx_spec M k hfin γ' (ho' γ' rfl)).1; omega
  | some γ =>
    cases o' with
    | none =>
      simp only [cellIdx] at h
      have := (symIdx_spec M k hfin γ (ho γ rfl)).1; omega
    | some γ' =>
      simp only [cellIdx] at h
      rw [symIdx_inj M k hfin (ho γ rfl) (ho' γ' rfl) h]

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_length (B j : ℕ) : (ucode B j).length = B := by
  simp only [ucode, List.length_append, List.length_replicate]; omega

theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih]; ring

theorem encCfg_length (M : FinTM2) (P : ℕ) (c : CfgT M) :
    (encCfg M P c).length = encLen M P := by
  unfold encCfg encLen
  rw [List.length_append, List.length_append, ucode_length, ucode_length,
    flatMap_const_length _ _ (P * width M)]
  · have : (kList M).length = Fintype.card M.K := by simp [kList]
    rw [this]; ring
  · intro k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _

theorem pushed_finite (M : FinTM2) : ∀ q : Turing.TM2.Stmt M.Γ M.Λ M.σ, (pushed M q).Finite := by
  intro q
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

theorem sym_finite (M : FinTM2) [Finite (M.Γ M.k₁)] (k : M.K) : (Sym M k).Finite := by
  apply Set.Finite.union
  · have hU : (⋃ l, pushed M (M.m l)).Finite := Set.finite_iUnion (fun l => pushed_finite M _)
    exact hU.preimage (fun _ _ _ _ h => by simpa using h)
  · by_cases h0 : k = M.k₀
    · subst h0; exact Set.toFinite _
    · by_cases h1 : k = M.k₁
      · subst h1; exact Set.toFinite _
      · convert Set.finite_empty
        ext γ; simp [h0, h1]

theorem encCfg_inj (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c c' : CfgT M)
    (hc : Good M P c) (hc' : Good M P c') (h : encCfg M P c = encCfg M P c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  have hfin := sym_finite M
  unfold encCfg at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [ucode_length, ucode_length])
  obtain ⟨h2, h3⟩ := List.append_inj h2 (by rw [ucode_length, ucode_length])
  have hl := labIdx_inj M (ucode_inj (labIdx_le M _) (labIdx_le M _) h1)
  have hv := stIdx_inj M (ucode_inj (stIdx_le M _) (stIdx_le M _) h2)
  have hlen : ∀ (T : ∀ k, List (M.Γ k)) (k : M.K),
      ((List.range P).flatMap (fun i => ucode (width M) (cellIdx M k (T k)[i]?))).length =
        P * width M := by
    intro T k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _
  have hS : S = S' := by
    funext k
    have hk := flatMap_inj_of_length _ _ (P * width M) (hlen S) (hlen S') (kList M) h3 k
      (by simp [kList])
    have hi := flatMap_inj_of_length _ _ (width M) (fun _ => ucode_length _ _)
      (fun _ => ucode_length _ _) _ hk
    have hsz : ∀ (T : ∀ k, List (M.Γ k)), stackSize M ⟨l, v, T⟩ ≤ P → (T k).length ≤ P := by
      intro T hT
      have : (T k).length ≤ ∑ k, (T k).length :=
        Finset.single_le_sum (f := fun k => (T k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      exact this.trans hT
    have hsz' : ∀ (T : ∀ k, List (M.Γ k)), stackSize M ⟨l', v', T⟩ ≤ P → (T k).length ≤ P := by
      intro T hT
      have : (T k).length ≤ ∑ k, (T k).length :=
        Finset.single_le_sum (f := fun k => (T k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      exact this.trans hT
    have hL := hsz S hc.2
    have hL' := hsz' S' hc'.2
    apply List.ext_getElem?
    intro i
    by_cases hiP : i < P
    · have := hi i (List.mem_range.mpr hiP)
      have ho : ∀ γ ∈ (S k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc.1 k γ (List.mem_of_getElem? hγ)
      have ho' : ∀ γ ∈ (S' k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc'.1 k γ (List.mem_of_getElem? hγ)
      exact cellIdx_inj M k (hfin k) ho ho'
        (ucode_inj (cellIdx_le M k (hfin k) _ ho) (cellIdx_le M k (hfin k) _ ho') this)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst hl hv hS
  rfl

end ArcKayles192.PSPACE.QBFH
end


open ArcKayles192.PSPACE.QBFH Turing

theorem solution (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c c' : CfgT M)
    (hc : Good M P c) (hc' : Good M P c') (h : encCfg M P c = encCfg M P c') : c = c' :=
  ArcKayles192.PSPACE.QBFH.encCfg_inj M P c c' hc hc' h
