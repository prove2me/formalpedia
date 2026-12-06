-- Prove2me | solution 1 for GlobalTheory.T.relIndex_levelUnipotent_coprime_prime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:12:03.353283+00:00
-- url     : https://prove2.me/submissions/3ae61a90-2a25-4fb2-b923-0d002526da2c

import Mathlib
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrimeStatement
import Theorems.hex_e8.hex_79.Thm_Formalism_UG_P_glint_finite_residueField
import Theorems.hex_87.hex_25.Thm_GlobalTheory_UniLevelIndex_coprime_prod_pow_sub_one
import Theorems.hex_25.hex_d2.Thm_GlobalTheory_UniLevelIndex_prime_dvd_card_residue
import Theorems.hex_b2.hex_57.Thm_GlobalTheory_UniLevelIndex_redGL_surjective
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_UniLevelIndex_res_toVS_eq_one_iff
import Theorems.hex_11.hex_c8.Thm_GlobalTheory_UniLevelIndex_res_toVS_eq_zero_iff
import Theorems.hex_9e.hex_f1.Thm_GlobalTheory_UniLevelIndex_unip_index
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
namespace GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
theorem relIndex_coprime : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (s : SplitPlace L) (r p : ℕ)
    (H : Subgroup (GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L)))), p.Prime → s.Above p → r ≤ n →
    (∀ g, g ∈ H ↔ NG.UniRT s r g) →
    Nat.Coprime (H.relIndex (Formalism.UG.GLint (Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring)) p := by
  intro L _ _ _ n s r p H hp hA _ hH
  classical
  haveI : Finite (IsLocalRing.ResidueField (s.v.adicCompletionIntegers (maximalRealSubfield L))) :=
    Formalism.UG.P.glint_finite_residueField s.v
  let ι := Formalism.UG.bc (n := Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring.subtype
  have hG : Formalism.UG.GLint (Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring = ι.range := rfl
  rw [hG, MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
  have hmem : ∀ g, g ∈ H.comap ι ↔ NG.UniRT s r (ι g) := fun g => hH (ι g)
  have hker : (redGL s.v n).ker ≤ H.comap ι := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have he : ∀ a b, IsLocalRing.residue _ (toVS s.v ((g : Matrix (Fin n) (Fin n) _) a b)) =
        (1 : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (s.v.adicCompletionIntegers (maximalRealSubfield L)))) a b :=
      fun a b => by
        have := congrArg (fun M : GL (Fin n) (IsLocalRing.ResidueField (s.v.adicCompletionIntegers (maximalRealSubfield L))) => (M : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (s.v.adicCompletionIntegers (maximalRealSubfield L)))) a b) hg
        exact this
    have hoff : ∀ a b : Fin n, a ≠ b → Valued.v (((ι g : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) a b) < 1 := by
      intro a b hab
      have h2 := he a b
      rw [Matrix.one_apply_ne hab] at h2
      exact (res_toVS_eq_zero_iff s.v _).1 h2
    refine (hmem g).2 ⟨⟨⟨g, rfl⟩, fun a b ha hb => hoff a b ?_⟩, fun a b _ _ => ⟨fun hba => hoff a b ?_, fun hab => ?_⟩⟩
    · intro h; subst h; omega
    · intro h; subst h; exact lt_irrefl _ hba
    · subst hab
      have h2 := he a a
      rw [Matrix.one_apply_eq] at h2
      exact (res_toVS_eq_one_iff s.v _).1 h2
  rw [← Subgroup.index_map_eq (H.comap ι) (redGL_surjective s.v n) hker]
  have hU : Formalism.L2.DIV.unip (IsLocalRing.ResidueField (s.v.adicCompletionIntegers (maximalRealSubfield L))) n ≤
      (H.comap ι).map (redGL s.v n) := by
    intro M hM
    obtain ⟨h0, h1⟩ := hM
    let lift := Function.surjInv (IsLocalRing.residue_surjective (R := s.v.adicCompletionIntegers (maximalRealSubfield L)))
    let B : Matrix (Fin n) (Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring := fun i j =>
      if j < i then 0 else if i = j then 1 else ofVS s.v (lift ((M : Matrix (Fin n) (Fin n) _) i j))
    have hlow : ∀ i j, j < i → B i j = 0 := by intro i j h; simp [B, h]
    have hdiag : ∀ i, B i i = 1 := by intro i; simp [B]
    have hdet : B.det = 1 := by
      rw [Matrix.det_of_upperTriangular hlow]
      simp [hdiag]
    let g := Matrix.nonsingInvUnit B (by rw [hdet]; exact isUnit_one)
    have hgB : ((ι g : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) = fun i j => ((B i j : _) : s.v.adicCompletion (maximalRealSubfield L)) := rfl
    have hlowK : ∀ a b : Fin n, b < a → Valued.v (((ι g : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) a b) < 1 := by
      intro a b h
      rw [hgB]
      simp only [hlow a b h, ZeroMemClass.coe_zero, map_zero]
      exact zero_lt_one
    refine ⟨g, (hmem g).2 ⟨⟨⟨g, rfl⟩, fun a b ha hb => hlowK a b ?_⟩, fun a b _ _ => ⟨fun hba => hlowK a b hba, fun hab => ?_⟩⟩, ?_⟩
    · exact Fin.lt_def.2 (by omega)
    · subst hab
      rw [hgB]
      simp only [hdiag, OneMemClass.coe_one, sub_self, map_zero]
      exact zero_lt_one
    · apply Units.ext
      ext i j
      show IsLocalRing.residue _ (toVS s.v (B i j)) = (M : Matrix (Fin n) (Fin n) _) i j
      by_cases hji : j < i
      · rw [hlow i j hji, map_zero, map_zero]
        exact (h0 hji).symm
      · by_cases hij : i = j
        · subst hij
          rw [hdiag, map_one, map_one, h1]
        · simp only [B, if_neg hji, if_neg hij]
          exact Function.surjInv_eq _ _
  refine Nat.Coprime.coprime_dvd_left (Subgroup.index_dvd_of_le hU) ?_
  rw [unip_index]
  exact coprime_prod_pow_sub_one n hp (prime_dvd_card_residue s.v hp hA) Nat.card_pos
end GlobalTheory.UniLevelIndex
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (s : SplitPlace L) (r p : ℕ) (H : Subgroup (GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L)))), p.Prime → s.Above p → r ≤ n → (∀ g, g ∈ H ↔ NG.UniRT s r g) → Nat.Coprime (H.relIndex (Formalism.UG.GLint (Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring)) p := by
  first | exact @GlobalTheory.UniLevelIndex.relIndex_coprime | exact GlobalTheory.UniLevelIndex.relIndex_coprime | (intros; apply GlobalTheory.UniLevelIndex.relIndex_coprime <;> assumption)
