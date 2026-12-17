-- Prove2me | solution 1 for IntrinsicCutCost.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:24:15.582381+00:00
-- url     : https://prove2.me/submissions/857ada72-485c-4fa8-ac85-ca85ff5e2a28

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open IntrinsicCutCost
open Matrix

namespace ICCLemma32

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Restriction of a binary vector to the columns `{c | P c.1}`. -/
noncomputable def restr (P : D → Prop) :
    BinVec D →ₗ[ZMod 2] ({c : D × Fin 2 // P c.1} → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun c : {c : D × Fin 2 // P c.1} => c.1)

lemma key {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (P : D → Prop) [DecidablePred P] :
    (H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1)).rank +
      Module.finrank (ZMod 2)
        ((Submodule.span (ZMod 2) (Set.range H) ⊓ LinearMap.ker (restr P) :
          Submodule (ZMod 2) (BinVec D))) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H)) := by
  set S := Submodule.span (ZMod 2) (Set.range H) with hS
  rw [Matrix.rank_eq_finrank_span_row]
  have erow : (H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1)).row =
      H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1) := rfl
  rw [erow]
  have hsub : H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1) = fun i => restr P (H i) := by
    funext i j; rfl
  have hrange : Set.range (H.submatrix id (fun c : {c : D × Fin 2 // P c.1} => c.1)) =
      (restr P) '' Set.range H := by
    rw [hsub]
    exact Set.range_comp (restr P) H
  rw [hrange, Submodule.span_image, ← LinearMap.range_domRestrict]
  have h := LinearMap.finrank_range_add_finrank_ker ((restr P).domRestrict S)
  rw [LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S ((LinearMap.ker (restr P)).comap S.subtype),
    Submodule.map_comap_subtype] at h
  exact h

lemma supp_eq (S : Submodule (ZMod 2) (BinVec D)) (P : D → Prop) (T : Set D)
    (hT : ∀ q, q ∉ T ↔ P q) : S ⊓ LinearMap.ker (restr P) = supportedIn S T := by
  unfold supportedIn
  congr 1
  ext v
  rw [LinearMap.mem_ker]
  change restr P v = 0 ↔ ∀ q, q ∉ T → ∀ i, v (q, i) = 0
  constructor
  · intro h q hq i
    have := congrFun h ⟨(q, i), (hT q).mp hq⟩
    simpa [restr, LinearMap.funLeft] using this
  · intro h
    funext c
    simp only [restr, LinearMap.funLeft_apply, Function.comp_apply, Pi.zero_apply]
    exact h c.1.1 ((hT c.1.1).mpr c.2) c.1.2

lemma disj_le (S : Submodule (ZMod 2) (BinVec D)) (T : Set D) :
    Module.finrank (ZMod 2) (supportedIn S T) + Module.finrank (ZMod 2) (supportedIn S Tᶜ) ≤
      Module.finrank (ZMod 2) S := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn S T) (supportedIn S Tᶜ)
  have h2 : supportedIn S T ⊓ supportedIn S Tᶜ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    rw [Submodule.mem_inf] at hv
    obtain ⟨hv1, hv2⟩ := hv
    unfold supportedIn at hv1 hv2
    rw [Submodule.mem_inf] at hv1 hv2
    have hv1' : ∀ q, q ∉ T → ∀ i, v (q, i) = 0 := hv1.2
    have hv2' : ∀ q, q ∉ Tᶜ → ∀ i, v (q, i) = 0 := hv2.2
    funext ⟨q, i⟩
    by_cases hq : q ∈ T
    · exact hv2' q (by simpa using hq) i
    · exact hv1' q hq i
  have h3 : supportedIn S T ⊔ supportedIn S Tᶜ ≤ S := sup_le inf_le_left inf_le_left
  have h4 := Submodule.finrank_mono h3
  rw [h2, finrank_bot] at h1
  omega

end ICCLemma32

open ICCLemma32 in
/-- Lemma 3.2 (arXiv:2609.39705v2, p. 14, eq. (3.2)): for every binary symplectic check matrix
`H` (rows indexed by `Fin m`, columns by qubit × {X, Z}; dependent rows allowed) with row space
`S`, `χ_U(S) = rank H_U + rank H_{Uᶜ} − rank H`, where `H_U` keeps both the X and the Z column
of every qubit of `U`. -/
theorem solution {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
    (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (U : Finset D) :
    (chi (Submodule.span (ZMod 2) (Set.range H)) (U : Set D) : ℤ) =
      ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1)).rank : ℤ) +
        ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1)).rank : ℤ) -
        (H.rank : ℤ) := by
  have hU := key H (fun q => q ∈ U)
  have hUc := key H (fun q => q ∉ U)
  rw [supp_eq _ (fun q => q ∈ U) ((U : Set D)ᶜ) (by intro q; simp)] at hU
  rw [supp_eq _ (fun q => q ∉ U) (U : Set D) (by intro q; simp)] at hUc
  have hH : H.rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H)) := by
    rw [Matrix.rank_eq_finrank_span_row]; rfl
  have hd := disj_le (Submodule.span (ZMod 2) (Set.range H)) (U : Set D)
  unfold chi
  rw [Nat.sub_sub, Nat.cast_sub hd]
  push_cast
  zify at hU hUc hH
  linarith
