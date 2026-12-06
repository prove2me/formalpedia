-- Prove2me | solution 1 for GlobalTheory.SpanInhab.exists_split_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:27.420302+00:00
-- url     : https://prove2.me/submissions/e01376c3-cac1-4d65-94b4-595d22d78ee4

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsNab
import Definitions.hex_b5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelMulSplit
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEquivariantFunOnSpanningFamilies
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapsClosed
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSpanningHypotheses
import Theorems.hex_96.hex_53.Thm_GlobalTheory_SpanInhab_exists_prime_jacobi_neg
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e2.hex_89.Thm_GlobalTheory_exists_level_mul_split
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.SpanInhab
namespace GlobalTheory.SpanInhab
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Geo.Tor.Level H) :
    ∃ (pd : ℕ) (J : Ideal (𝓞 E)) (l₂ : Geo.Tor.Level H) (c : Coeff l) (c₂ : Coeff l₂), pd.Prime ∧ 3 < pd ∧
      c₂.F = c.F ∧ l.Dvd l₂ ∧ l₂.M = l.M * pd ∧ pd.Coprime l.M ∧ l₂.Mb = l.Mb * J ∧
      J ⊔ J.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ ∧ l₂.A = l.A := by
  have hM := l.three_le
  obtain ⟨p, hN, hp, hj⟩ := exists_prime_jacobi_neg (d := H.d) (Nat.odd_iff.2 (by have := H.d_mod; omega)) l.M
  have hco : p.Coprime l.M := (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨J, h1, h2, h3⟩ := (GlobalTheory.exists_level_mul_split E H l).2 p hp (by omega) hj
  obtain ⟨l₂, hd, hM₂, hMb, hA⟩ := (GlobalTheory.exists_level_mul_split E H l).1 p J (hp.odd_of_ne_two (by omega)) hco h1 h2 h3
  let c₂ : Coeff l₂ := LevelExist.minCoeff l₂
  have hz : zeta l.M' ∈ c₂.F := by
    obtain ⟨k, hk⟩ := LevelExist.zeta_eq_pow_of_dvd (LevelExist.M'_pos l₂)
      (show l.M' ∣ l₂.M' from Nat.lcm_dvd (hd.1.trans (Nat.dvd_lcm_left _ _)) (hd.2.2.trans (Nat.dvd_lcm_right _ _)))
    rw [hk]
    exact pow_mem c₂.zeta_mem k
  have hle : KA l ≤ c₂.F := by
    have := c₂.le
    unfold KA at this ⊢
    rwa [hA] at this
  exact ⟨p, J, l₂, ⟨c₂.F, c₂.fin, c₂.conj, hz, hle⟩, c₂, hp, by omega, rfl, hd, hM₂, hco, hMb, h3, hA⟩
end GlobalTheory.SpanInhab
