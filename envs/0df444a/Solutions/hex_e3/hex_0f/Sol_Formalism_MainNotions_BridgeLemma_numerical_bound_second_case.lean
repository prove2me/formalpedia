-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.numerical_bound_second_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:24:55.948303+00:00
-- url     : https://prove2.me/submissions/e50fd8c6-7678-468a-9d5a-e0d555a20e4a

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_60.hex_f8.Thm_P2M_Formalism_HermitianLatticeCounting_P_minBoundSecond__fa09391593a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k r : ℕ) (Ca C A G T T' g v t Dr sh ch la lc pa pc hs Jop dim : ℝ)
    (hr : 1 ≤ r) (hk : 2 * r + 6 ≤ k) (hCa : 0 < Ca) (hCaC : Ca ≤ C) (hCk : C ≤ k)
    (hA : 6 * Real.exp 1 * Real.pi * A ≤ C) (hG : 0 < G) (hT : 0 < T) (hT' : 0 < T') (hg : 1 ≤ g) (hv : 1 ≤ v)
    (ht : 0 < t) (hDr : 0 < Dr)
    (hlac : la ≤ lc) (hpa : 1 ≤ pa) (hpac : pa ≤ pc) (hhs : 0 ≤ hs) (hJop : 0 ≤ Jop) (hdim : 0 < dim)
    (hDl : Dr ^ (2 * r + 4) ≤ la) (hsh : 0 < sh) (hch : 0 ≤ ch) (hcs : ch ^ 2 = sh ^ 2 + 1)
    (hGs : G = T * T' * Dr ^ 2 * sh ^ 2) (hTA : T' / T ≤ A) (hlow : (k : ℝ) ^ (3 * r) ≤ g⁻¹ ^ (2 * r + 2) * T' * t)
    (hL2 : nv k r G T g v * hs / dim ≤ la * t⁻¹ ^ k)
    (hABS : Jop ≤ pa * (Ca / (k * v)) ^ (r * (k - 2 - r)) * Dr⁻¹ ^ (k - 2 - r)) (hrank : hs ≤ dim * Jop ^ 2) :
    nv k r G T g v * hs * ((1 + ch) / sh) ^ (2 * k) * T⁻¹ ^ k / dim ≤ lc * pc ^ 2 * (C / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hv0 : 0 < v := by linarith
  have hg0 : 0 < g := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hTA
  have hcond : v⁻¹ ^ k * (Ca / (k * v)) ^ (2 * r * (k - 2 - r)) ≤ 1 := by
    refine mul_le_one₀ (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hv)) (by positivity)
      (pow_le_one₀ (by positivity) ?_)
    rw [div_le_one (by positivity)]
    nlinarith
  have h := Formalism.HermitianLatticeCounting.P.minBoundSecond' k r Ca A G T T' g v t Dr sh ch la pa (Real.sqrt hs) Jop dim hr hk hCa hG hT hT' hg
    hv0 ht hDr hpa hdim hJop (Real.sqrt_nonneg _) hcond hDl hsh hch hcs hGs hTA hlow
    (by rw [Real.sq_sqrt hhs]; exact hL2) hABS (by rw [Real.sq_sqrt hhs]; exact hrank)
  rw [Real.sq_sqrt hhs] at h
  refine h.trans ?_
  have hla : 0 ≤ la := le_trans (by positivity) hDl
  have hbase : 6 * Real.exp 1 * Real.pi * A / (k * g ^ (2 * r + 2)) ≤ C / k := by
    have hgp : (1 : ℝ) ≤ g ^ (2 * r + 2) := one_le_pow₀ hg
    rw [div_le_div_iff₀ (by positivity) hk0]
    have hC0 : 0 ≤ C := le_trans hCa.le hCaC
    have : 6 * Real.exp 1 * Real.pi * A ≤ C * g ^ (2 * r + 2) := by nlinarith
    nlinarith
  have hb0 : 0 ≤ 6 * Real.exp 1 * Real.pi * A / (k * g ^ (2 * r + 2)) := by positivity
  have hlc : 0 ≤ lc := hla.trans hlac
  have hpc : 0 ≤ pc := le_trans zero_le_one (hpa.trans hpac)
  gcongr
end Formalism.MainNotions.BridgeLemma
