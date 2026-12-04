-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo.numeric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:09:18.964605+00:00
-- url     : https://prove2.me/submissions/94407485-2b98-4ff4-afb9-6ddfda51b23a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_74.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelRankBoundNormValuationStatement
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeKernelRankBoundNormStatement
import Definitions.hex_a7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperMultiplicationKernelStatement
import Definitions.hex_6e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteKernelNonzeroStatement
import Definitions.hex_72.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormalGermLocalStatement
import Definitions.hex_35.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientOfPowerFnsStatement
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFnsStatement
import Definitions.hex_ea.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLatticeStatement
import Definitions.hex_28.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientBilinearStatement
import Definitions.hex_9e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometric
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
namespace GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
theorem _root_.solution {p : ℕ} [Fact p.Prime] {n N ρ₀ r d d' D A M : ℕ} (hn : 0 < n) (hN : N = n * ρ₀)
    (hdd : d = d' + N) (h2 : 2 * d = n * r) (hA : A ^ n = M ^ (2 * d')) (hM : M ≠ 0) (hD : p ^ D ∣ A) :
    ρ₀ * padicValNat p M + D + ρ₀ * padicValNat p M ≤ r * padicValNat p M := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hA
    exact pow_ne_zero _ hM hA.symm
  have h3 : n * padicValNat p A = 2 * d' * padicValNat p M := by
    rw [← padicValNat.pow, hA, padicValNat.pow]
  have h4 : D ≤ padicValNat p A := (padicValNat_dvd_iff_le hA0).1 hD
  have h5 : n * (ρ₀ * padicValNat p M + D + ρ₀ * padicValNat p M) ≤ n * (r * padicValNat p M) := by
    have e : n * r = 2 * d' + 2 * (n * ρ₀) := by rw [← h2, hdd, hN]; ring
    calc n * (ρ₀ * padicValNat p M + D + ρ₀ * padicValNat p M)
        = 2 * (n * ρ₀) * padicValNat p M + n * D := by ring
      _ ≤ 2 * (n * ρ₀) * padicValNat p M + n * padicValNat p A := by gcongr
      _ = (2 * d' + 2 * (n * ρ₀)) * padicValNat p M := by rw [h3]; ring
      _ = n * (r * padicValNat p M) := by rw [← e]; ring
  exact Nat.le_of_mul_le_mul_left h5 hn
end GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
