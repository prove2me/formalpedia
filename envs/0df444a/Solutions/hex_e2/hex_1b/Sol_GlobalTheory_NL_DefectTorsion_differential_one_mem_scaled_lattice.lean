-- Prove2me | solution 1 for GlobalTheory.NL.DefectTorsion.differential_one_mem_scaled_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:18:07.817184+00:00
-- url     : https://prove2.me/submissions/f6842578-a3f7-4913-81a0-82abb641c5c5

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fKsOntoUpToPow
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumpsStatement
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefectTorsionSecondCohomologyKernel
import Theorems.hex_7d.hex_19.Thm_GlobalTheory_NL_DefectTorsion_isUnit_of_sub_one
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_NL_DefectTorsion_mem_aN
import Theorems.hex_5c.hex_ae.Thm_GlobalTheory_NL_DefectTorsion_mem_invN
import Theorems.hex_72.hex_10.Thm_P2M_GlobalTheory_NL_DefectTorsion__D_smulA_9692eaf291c9
import Theorems.hex_90.hex_73.Thm_P2M_GlobalTheory_NL_DefectTorsion___smulA_a48830107a81
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.DefectTorsion
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
private theorem phiA_X_eq_X_mul_Q : W.φA W.X = W.X * W.Q := by
  have hπ : W.φA letπ = letπ * W.q := by
    funext i
    show W.φ₀ PowerSeries.X = PowerSeries.X * W.q₀
    exact W.φ₀_X
  show (W.φA * W.φA ^ (W.s - 1)) letπ = (W.φA ^ (W.s - 1)) letπ * (W.φA ^ (W.s - 1)) W.q
  rw [← pow_succ', pow_succ]
  show (W.φA ^ (W.s - 1)) (W.φA letπ) = _
  rw [hπ, map_mul]
end Generic
end GlobalTheory.NL.DefectTorsion
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.DefectTorsion
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
theorem solution (T : LocLat G Qp LL O) (M : ℕ) (h2 : p2 W T)
    (hφ : ∀ x ∈ W.N T, W.Q ^ M • W.φD T x ∈ W.N T)
    (hQ : ∃ w : LetA O n, W.γA W.gam W.Q = w * W.Q ∧ w - 1 ∈ Ideal.span {W.X})
    (y z : W.DD T) (hy : y ∈ invN W T (W.Q ^ M)) (hz : z ∈ aN W T W.X) :
    W.Q ^ M • ((W.γ T y - y) - (W.φD T z - z)) ∈ aN W T W.X := by
  obtain ⟨w, hw, hw1⟩ := hQ
  obtain ⟨u, rfl⟩ := isUnit_of_sub_one W w hw1
  have hm : W.Q ^ M • y ∈ W.N T := (mem_invN W T _ y).1 hy
  obtain ⟨m', hm', rfl⟩ := (mem_aN W T W.X z).1 hz
  have hA : W.Q ^ M • W.γ T y = (↑(u⁻¹ ^ M) : LetA O n) • W.γ T (W.Q ^ M • y) := by
    rw [γ_smulA, map_pow, hw, mul_pow, ← smul_smul, smul_smul (↑(u⁻¹ ^ M) : LetA O n),
      Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow, one_smul]
  have hX1 : W.X ∣ (↑u⁻¹ : LetA O n) - 1 := by
    have e : (↑u⁻¹ : LetA O n) - 1 = -(↑u⁻¹ : LetA O n) * (↑u - 1) := by
      linear_combination (Units.inv_mul u)
    rw [e]
    exact Dvd.dvd.mul_left (Ideal.mem_span_singleton.1 hw1) _
  have hXc : W.X ∣ (↑(u⁻¹ ^ M) : LetA O n) - 1 := by
    rw [Units.val_pow_eq_pow_val]
    have h3 := sub_dvd_pow_sub_pow ((↑u⁻¹ : LetA O n)) 1 M
    rw [one_pow] at h3
    exact hX1.trans h3
  obtain ⟨c, hc⟩ := hXc
  rw [smul_sub]
  refine Submodule.sub_mem _ ?_ ?_
  · have e : W.Q ^ M • (W.γ T y - y) = (↑(u⁻¹ ^ M) : LetA O n) • (W.γ T (W.Q ^ M • y) - W.Q ^ M • y)
        + (W.X * c) • (W.Q ^ M • y) := by
      rw [← hc, smul_sub, hA, sub_smul, one_smul, smul_sub]
      abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h2.2.2 _ hm)) ?_
    rw [mul_smul]
    exact (mem_aN W T W.X _).2 ⟨_, Submodule.smul_mem _ c hm, rfl⟩
  · rw [smul_sub]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [φD_smulA, phiA_X_eq_X_mul_Q W]
      refine (mem_aN W T W.X _).2 ⟨W.Q • (W.Q ^ M • W.φD T m'), Submodule.smul_mem _ _ (hφ m' hm'), ?_⟩
      simp only [smul_smul]
      congr 1
      ring
    · exact (mem_aN W T W.X _).2 ⟨W.Q ^ M • m', Submodule.smul_mem _ _ hm', smul_comm _ _ _⟩
