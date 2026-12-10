-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI.trOK_YY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:12:51.787001+00:00
-- url     : https://prove2.me/submissions/fb3e4eb9-6125-4fbd-9381-c2b1608082bb

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_87.hex_fe.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HfArith
import Definitions.hex_af.hex_92.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrdUnimod
import Definitions.hex_98.hex_ae.Def_Lemmata_PowMulVecEigenvalue_PowMulVecEig
import Definitions.hex_84.hex_a2.Def_Lemmata_GeneralBFactThirdBis_Imports
import Definitions.hex_92.hex_e4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HermitianPairingIntegral
import Theorems.hex_e5.hex_7e.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_add_left
import Theorems.hex_e8.hex_c2.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_add_right
import Theorems.hex_17.hex_8a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_zero_left
import Theorems.hex_36.hex_f4.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_zero_right
import Theorems.hex_ac.hex_1c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_smul_left
import Theorems.hex_d7.hex_58.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_smul_right
import Theorems.hex_98.hex_48.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_esmul_left
import Theorems.hex_e6.hex_69.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_esmul_right
import Theorems.hex_15.hex_95.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_sE_hom
import Theorems.hex_8e.hex_5c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_trOK_zero
import Theorems.hex_fc.hex_52.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_trOK_add
import Theorems.hex_23.hex_aa.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_trOK_mul
import Theorems.hex_4f.hex_41.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_TI_trOK_gen
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits Matrix
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable (D : Car)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI
theorem _root_.solution {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : letI := D.host.cmStar; IsSDLat D.host.E N L)
    (hL' : letI := D.host.cmStar; IsSDLat D.host.E N' L')
    (A B : Matrix (Fin N') (Fin N) D.host.E) (hA : A ∈ YYl D L L') (hB : B ∈ YYl D L L') :
    TrOK D (sE D A B) := by

  have hgen : ∀ a ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E), ∀ A₀ ∈ homL D L L',
      ∀ b ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E), ∀ B₀ ∈ homL D L L',
      TrOK D (sE D (a • A₀) (b • B₀)) := by
    intro a ha A₀ hA₀ b hb B₀ hB₀
    rw [sE_esmul_left, sE_esmul_right, ← mul_assoc]
    exact trOK_gen D a b ha hb ⟨sE D A₀ B₀, sE_hom D L L' hL hL' A₀ B₀ hA₀ hB₀⟩
  have h1 : ∀ A ∈ YYl D L L', ∀ b ∈ (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E),
      ∀ B₀ ∈ homL D L L', TrOK D (sE D A (b • B₀)) := by
    intro A hA b hb B₀ hB₀
    induction hA using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨a, ha, A₀, hA₀, rfl⟩ := hA
      exact hgen a ha A₀ hA₀ b hb B₀ hB₀
    | zero => rw [sE_zero_left]; exact trOK_zero D
    | add A A' _ _ h2 h3 => rw [sE_add_left]; exact trOK_add D h2 h3
    | smul o A _ h2 => rw [sE_smul_left]; exact trOK_mul D h2 o
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨b, hb, B₀, hB₀, rfl⟩ := hB
    exact h1 A hA b hb B₀ hB₀
  | zero => rw [sE_zero_right]; exact trOK_zero D
  | add B B' _ _ h2 h3 => rw [sE_add_right]; exact trOK_add D h2 h3
  | smul o B _ h2 => rw [sE_smul_right]; exact trOK_mul D h2 (cO D o)
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.TI
