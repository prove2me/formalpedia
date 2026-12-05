-- Prove2me | solution 1 for GlobalTheory.NL.BaseField.io_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:52:06.768405+00:00
-- url     : https://prove2.me/submissions/f4a1d9e4-0ccc-4c55-93c5-244678a31138

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Definitions.hex_63.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeSpan
import Theorems.hex_9d.hex_50.Thm_GlobalTheory_NL_BaseField_n_ne_zero
import Theorems.hex_21.hex_78.Thm_GlobalTheory_NL_BaseField_series_ext
import Theorems.hex_7f.hex_90.Thm_P2M_GlobalTheory_NL_BaseField__A_letE_60d32ed2e72e
import Theorems.hex_03.hex_2d.Thm_P2M_GlobalTheory_WachTensor_ioE__E_83de48f5e60b
import Theorems.hex_87.hex_dd.Thm_P2M_GlobalTheory_WachTensor_ioE__E_f041a5d009b8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.BaseField
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {PD' : PeriodData G' Qp K₀' K' B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n n' : ℕ}
    {W : LocWach PD LL O v n} {W' : LocWach PD' LL O v n'} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {gR' : G' → (RW →ₐ[O] RW)}
    {πA : RA} (E : EtTie W RA RW inclR φR gR πA) (E' : EtTie W' RA RW inclR φR gR' πA)
theorem solution (hO : Function.Injective (algebraMap O LL)) (hd : Descends E') (hi : Function.Injective inclR)
    (hint : ∀ x : W'.EE, (∃ y, inclR y = E'.ioE x) → ∃ a : LetA O n', algebraMap _ W'.EE a = x)
    (hH : ∀ g' : G', W'.resΓ g' = 1 → ∃ g : G, W.resΓ g = 1 ∧ gR g = gR' g')
    (hsep : ∀ x : RA, (∀ k : ℕ, πA ^ k ∣ x) → x = 0) (a : LetA O n) : ∃ a', E'.io a' = E.io a := by
  classical
  haveI : NeZero n := ⟨n_ne_zero W⟩
  have h1 := hd (ZMod n) (fun i j => if j = i - 1 then 1 else 0)
    (fun i => E.ioE (algebraMap (LetA O n) W.EE (letE i))) ?_ ?_
  · have h2 : ∀ i, ∃ a', E'.io a' = E.io (letE i) := by
      intro i
      obtain ⟨e, he⟩ := h1 i
      rw [E.ioE_ext] at he
      obtain ⟨a', rfl⟩ := hint e ⟨_, he.symm⟩
      rw [E'.ioE_ext] at he
      exact ⟨a', hi he⟩
    choose u hu using h2
    have h3 : ∀ f : PowerSeries O, E'.io (fun _ => f) = E.io (fun _ => f) := fun f =>
      series_ext (E'.io.comp (AlgHom.pi fun _ => AlgHom.id O _)) (E.io.comp (AlgHom.pi fun _ => AlgHom.id O _)) πA
        E'.io_π E.io_π hsep f
    refine ⟨∑ i, u i * fun _ => a i, ?_⟩
    simp only [map_sum, map_mul, hu, h3]
    simp only [← map_mul, ← map_sum]
    congr 1
    funext k
    simp [letE, Finset.sum_apply, Pi.single_apply]
  · intro g' hg' i
    obtain ⟨g, hg, e⟩ := hH g' hg'
    rw [← e, ← ioE_γE E hO, hg, map_one]
    rfl
  · intro i
    rw [Finset.sum_eq_single (i - 1) (fun j _ hj => by simp [hj]) (by simp), if_pos rfl, map_one, one_mul,
      ← ioE_φE E hO, W.φE_ext]
    exact congrArg _ (congrArg _ (φA_letE W i).symm)
