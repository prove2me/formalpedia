-- Prove2me | solution 1 for period_ring_base.base_no_kummer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:18:59.453202+00:00
-- url     : https://prove2.me/submissions/21878f4b-1a70-4977-94c8-f64cbb136a71

import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsCoeEqUntiltPFlat
import Definitions.hex_a3.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsBeta
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Definitions.hex_da.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_BasedP
import Theorems.hex_50.hex_50.Thm_Formalism_BasicNotions_CmpTie_Compat_aB
import Theorems.hex_95.hex_95.Thm_GlobalTheory_MemLoc_exists_locPrime_tied
import Theorems.hex_30.hex_0e.Thm_GlobalTheory_Pst_StLat_kummer_not_frac
import Theorems.hex_54.hex_7c.Thm_GlobalTheory_Pst_nontrivial_B
import Theorems.hex_f1.hex_df.Thm_GroundTheory_PAdicHodge_TeichLift_nontrivial_B
import Theorems.hex_5f.hex_ec.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_5120b5ecd0b0
import Theorems.hex_bf.hex_cf.Thm_P2M_period_ring_base_DualB_tie__B_c8a7613e0d07
import Theorems.hex_aa.hex_76.Thm_UpperTheory_Lit_Cmp_locTied6
import Theorems.hex_40.hex_95.Thm_UpperTheory_Lit_Drps_exists_beta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace period_ring_base
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∀ L : Fld l, FiniteDimensional ℚ_[l] L → ∀ x : B l,
    ¬ ∀ σ ∈ L.fixingSubgroup, σB σ x - x = qB l (κ σ) * t l := by
  intro L hL x h
  obtain ⟨P, AI, ⟨T0⟩⟩ := GlobalTheory.MemLoc.exists_locPrime_tied l
  obtain ⟨T⟩ := UpperTheory.Lit.Cmp.locTied6 l P AI ⟨T0⟩
  obtain ⟨β, hβ⟩ := UpperTheory.Lit.Drps.exists_beta T
  have := GlobalTheory.Pst.nontrivial_B P
  refine GlobalTheory.Pst.StLat.kummer_not_frac l P AI T0 ⟨L, hL⟩ 1 (T.eB.symm (x + qB l β * t l)) one_ne_zero fun g hg => ?_
  apply T.eB.injective
  rw [map_one, one_mul, one_mul, one_mul, one_mul, map_sub, DualB.tie_σB T, RingEquiv.apply_symm_apply, hβ, map_add,
    ← h g hg]
  ring
end period_ring_base
