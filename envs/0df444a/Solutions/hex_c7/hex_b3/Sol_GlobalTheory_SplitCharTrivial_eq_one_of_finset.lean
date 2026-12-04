-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.eq_one_of_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:16.847186+00:00
-- url     : https://prove2.me/submissions/503a3b08-f28f-4d96-9388-99f4d47d6ee0

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_50.hex_f6.Thm_GlobalTheory_SplitCharTrivial_mt_cutA
import Theorems.hex_e0.hex_2c.Thm_GlobalTheory_SplitCharTrivial_mt_ext
import Theorems.hex_08.hex_3a.Thm_GlobalTheory_SplitCharTrivial_cutA_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_IdemModTwo_pl_mul_pl
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_MovedSplit_exists_splitAt
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {ν : GA D V →* Circle}
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution (hs : ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ν g = 1)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) (hS : ∀ v ∈ S, SplitPl (cF D) v) :
    ∀ g : GA D V, (∑ v ∈ S, pl D v) • (Formalism.L2.Theta.mt V g - 1) = Formalism.L2.Theta.mt V g - 1 → ν g = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    rw [Finset.sum_empty, zero_smul] at hg
    rw [show g = 1 from mt_ext (sub_eq_zero.1 hg.symm), map_one]
  | insert v S hv ih =>
    intro g hg
    obtain ⟨e, he⟩ := GlobalTheory.MovedSplit.exists_splitAt D v (hS v (Finset.mem_insert_self _ _))
    have hp : pl D v * pl D v = pl D v := by
      rw [← map_mul, singleV_mul, GlobalTheory.SplitIdem.evalV_singleV_same, one_mul]
    have hp' : (1 - pl D v) * (1 - pl D v) = 1 - pl D v := by linear_combination hp
    have hσ : cA D (pl D v) = pl D v := cA_fj D _
    have hσ' : cA D (1 - pl D v) = 1 - pl D v := by rw [map_sub, map_one, hσ]
    have hq : pl D v * ∑ w ∈ S, pl D w = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun w hw => pl_mul_pl fun h => hv (h ▸ hw)
    rw [Finset.sum_insert hv] at hg
    rw [← cutA_mul V _ hp hσ hp' hσ' g, map_mul, hs e ((isSplitIdem_iff e).2 ⟨v, he⟩), one_mul]
    · refine ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) _ ?_
      rw [mt_cutA, add_sub_cancel_left, smul_smul]
      conv_rhs => rw [← hg, smul_smul]
      congr 1
      linear_combination hp
    · intro i j
      rw [mt_cutA, add_sub_cancel_left, he.2.2, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hp]
end GlobalTheory.SplitCharTrivial
