-- Prove2me | solution 1 for ValiantModel.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:09:48.866454+00:00
-- url     : https://prove2.me/submissions/ea05169a-0def-4b06-abf8-c9b670d53093

import Mathlib
import Definitions.hex_8d.hex_e5.Def_HighDimProb_Chaining_VcDim
import Definitions.hex_cc.hex_90.Def_ValiantModel_ClosureClass

section
open HighDimProb.Chaining

namespace ValiantModel.Dev.L48

open Classical in
theorem ncard_le (d k : ℕ) (Hd : Set (Hypothesis d)) :
    (ClosureClass Hd k).ncard ≤ 2 ^ ((d + 1) * (k + 1)) := by
  classical
  set P := Point d × Bool
  have hP : Fintype.card P = 2 ^ (d + 1) := by
    simp [P, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, pow_succ]
  let F : Finset (Hypothesis d) := (Finset.range (k + 1)).biUnion fun t =>
    (Finset.univ : Finset (Fin t → P)).image
      (fun v => closureOf (transcriptVS Hd (List.ofFn v)))
  have hsub : ClosureClass Hd k ⊆ (F : Set (Hypothesis d)) := by
    rintro g ⟨T, hT, -, rfl⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Set.mem_range]
    refine ⟨T.length, by omega, fun i => T.get i, ?_⟩
    rw [List.ofFn_get]
  calc (ClosureClass Hd k).ncard ≤ (F : Set (Hypothesis d)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = F.card := Set.ncard_coe_finset _
    _ ≤ ∑ t ∈ Finset.range (k + 1), (2 ^ (d + 1)) ^ t := by
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun t _ => ?_)
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hP]
    _ ≤ (2 ^ (d + 1)) ^ (k + 1) := by
        refine (Nat.geomSum_lt (m := 2 ^ (d + 1)) ?_ ?_ ).le
        · calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        · intro i hi; simpa using hi
    _ = 2 ^ ((d + 1) * (k + 1)) := by rw [← pow_mul]

theorem vc_le {d : ℕ} (C : Set (Hypothesis d)) (M : ℕ) (hC : C.ncard ≤ 2 ^ M) :
    vcDim C ≤ (M : ℕ∞) := by
  classical
  unfold vcDim
  refine iSup_le fun ⟨Λ, hΛ⟩ => ?_
  have hfin : Λ.Finite := Set.toFinite _
  haveI : Fintype Λ := hfin.fintype
  have hCfin : C.Finite := Set.toFinite _
  -- surjection from C onto (Λ → Bool)
  have hsurj : Function.Surjective (fun f : C => fun x : Λ => f.1 x.1) := by
    intro g
    obtain ⟨f, hf, h⟩ := hΛ g
    exact ⟨⟨f, hf⟩, funext h⟩
  haveI : Fintype C := hCfin.fintype
  have h1 : Fintype.card (Λ → Bool) ≤ Fintype.card C := Fintype.card_le_of_surjective _ hsurj
  have h2 : Fintype.card C = C.ncard := by rw [Set.ncard_eq_toFinset_card' C]; simp
  have h3 : 2 ^ Fintype.card Λ ≤ 2 ^ M := by
    have : Fintype.card (Λ → Bool) = 2 ^ Fintype.card Λ := by simp [Fintype.card_fun]
    omega
  have h4 : Fintype.card Λ ≤ M := (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  exact_mod_cast h4

theorem chk (d k : ℕ) (Hd : Set (Hypothesis d)) :
    (ClosureClass Hd k).ncard ≤ 2 ^ ((d + 1) * (k + 1)) ∧
      vcDim (ClosureClass Hd k) ≤ (((d + 1) * (k + 1) : ℕ) : ℕ∞) :=
  ⟨ncard_le d k Hd, vc_le _ _ (ncard_le d k Hd)⟩

end ValiantModel.Dev.L48

namespace ValiantModel
theorem chk_lemma_4_8 (d k : ℕ) (Hd : Set (Hypothesis d)) :
    (ClosureClass Hd k).ncard ≤ 2 ^ ((d + 1) * (k + 1)) ∧
      vcDim (ClosureClass Hd k) ≤ (((d + 1) * (k + 1) : ℕ) : ℕ∞) :=
  Dev.L48.chk d k Hd
end ValiantModel
end

theorem solution : type_of% @ValiantModel.chk_lemma_4_8 := @ValiantModel.chk_lemma_4_8
