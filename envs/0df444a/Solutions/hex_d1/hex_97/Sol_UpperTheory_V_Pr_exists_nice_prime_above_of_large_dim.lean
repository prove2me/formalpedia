-- Prove2me | solution 1 for UpperTheory.V.Pr.exists_nice_prime_above_of_large_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:27:46.181431+00:00
-- url     : https://prove2.me/submissions/a8d4255a-225b-4416-8987-bb5b72885ef5

import Definitions.hex_85.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_PropagationTheoremGL2
import Definitions.hex_e5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_NicePrimeEx
import Definitions.hex_29.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CharpolyCoeffsInSubalgebra
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_KrullDimLtOfNotLeTriangular
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsNicePrimeAboveOfLargeDim
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_bb.hex_19.Thm_UpperTheory_V_Fr_krull_dim_lt_of_not_le_triangular
import Theorems.hex_b4.hex_46.Thm_UpperTheory_V_Fr_l51
import Theorems.hex_82.hex_ed.Thm_UpperTheory_V_Pr_nicePrimeEx
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false

namespace UpperTheory.V.Pr
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [UpperTheory.V.Fr.IsCoef l O] (F : UpperTheory.V.Fr.Frame l (IsLocalRing.ResidueField O)) (C₀ n : ℕ), F.Ok C₀ → F.Big C₀ → (n = 2 ∨ n = 3) → ∀ (S : UpperTheory.V.Fr.Space O F n) (x : Ideal S.A) (L : S.Loc x), ¬ S.u.triP ≤ x → ∀ I : Ideal S.B, S.FinLam I → ∀ P : Ideal L.R, I ≤ L.π P → ((n * F.d + 1 : ℕ) : WithBot ℕ∞) ≤ UpperTheory.V.Pr.qdim P → ∃ p, UpperTheory.V.Pr.Nice L.ρ p ∧ P ≤ p := by
  intro l _ O _ _ _ _ F C₀ n hOk hBig hn S x L hx I hI P hIP hdim
  haveI := L.co
  haveI : IsLocalHom (algebraMap L.O' L.R) := L.co.isLocalHom
  haveI : CharP (IsLocalRing.ResidueField O) l := UpperTheory.V.Fr.IsCoef.char (O := O)
  obtain ⟨_, hP⟩ := UpperTheory.V.Fr.l51 hOk hn S x L hx
  obtain ⟨hM, hC⟩ := UpperTheory.V.Fr.krull_dim_lt_of_not_le_triangular hOk hn S x L hBig hx
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax : IsLocalRing.maximalIdeal O = Ideal.span {w} := hw.maximalIdeal_eq
  have hwO' : algebraMap O L.O' w ∈ IsLocalRing.maximalIdeal L.O' := by
    rw [← L.unr]
    exact Ideal.mem_map_of_mem _ (hmax ▸ Ideal.subset_span rfl)
  have hwR : algebraMap O L.R w ∈ IsLocalRing.maximalIdeal L.R := by
    rw [IsScalarTower.algebraMap_apply O L.O' L.R]
    exact map_nonunit (algebraMap L.O' L.R) _ hwO'
  let a : Option (F.V × Fin n × Fin n) → Ideal L.R := fun o =>
    match o with
    | none => L.ρ.triM
    | some (v, i, j) =>
      if i = j then ⊤ else
        Ideal.map L.b I ⊔ Ideal.map (algebraMap O L.R) (IsLocalRing.maximalIdeal O) ⊔
          Ideal.span {y | ∃ g ∈ F.Nv v, y = ↑((L.ρ.ψ v i) g) - ↑((L.ρ.ψ v j) g)}
  have hN : 1 ≤ n * F.d := by
    have h1 : 1 ≤ n := by rcases hn with h | h <;> omega
    have h2 : 1 ≤ F.d := by have := hBig.1; omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have ha : ∀ o, UpperTheory.V.Pr.qdim (a o) < ↑(n * F.d) := by
    intro o
    rcases o with _ | ⟨v, i, j⟩
    · exact hM
    · by_cases hij : i = j
      · simp only [a, hij, if_true]
        show ringKrullDim (L.R ⧸ (⊤ : Ideal L.R)) < _
        rw [ringKrullDim_eq_bot_of_subsingleton]
        exact WithBot.bot_lt_coe _
      · simp only [a, hij, if_false]
        exact hC I hI v i j hij
  obtain ⟨p, hp, hPp, hp1, hwp, hnot⟩ :=
    UpperTheory.V.Pr.nicePrimeEx L.R (algebraMap O L.R w) hwR (n * F.d) hN _ a ha P hdim
  have hmap : Ideal.map (algebraMap O L.R) (IsLocalRing.maximalIdeal O) ≤ p := by
    rw [hmax, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact hwp
  refine ⟨p, ⟨hp, hp1, ?_, ⟨?_, ?_⟩, ?_⟩, hPp⟩
  · have hl : ((l : ℕ) : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
      exact CharP.cast_eq_zero _ l
    have := hmap (Ideal.mem_map_of_mem (algebraMap O L.R) hl)
    simpa using this
  · intro h
    rw [hP, top_le_iff] at h
    exact hp.ne_top h
  · exact hnot none
  · intro v i j hij hco
    apply hnot (some (v, i, j))
    simp only [a, hij, if_false]
    refine sup_le (sup_le ?_ hmap) ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      exact hPp (hIP hy)
    · rw [Ideal.span_le]
      rintro y ⟨g, hg, rfl⟩
      exact hco g hg
end UpperTheory.V.Pr
