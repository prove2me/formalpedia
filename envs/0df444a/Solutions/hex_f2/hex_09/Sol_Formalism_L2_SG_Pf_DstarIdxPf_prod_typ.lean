-- Prove2me | solution 1 for Formalism.L2.SG.Pf.DstarIdxPf.prod_typ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:17.041095+00:00
-- url     : https://prove2.me/submissions/cef1b17f-1b91-4218-bada-713991667ef8

import Mathlib
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Theorems.hex_f4.hex_c4.Thm_Formalism_L2_SG_Pf_DstarIdxPf_card_over
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ff.hex_a9.Thm_Formalism_L2_SG_Pf_LocCP_not_both
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c9.hex_e8.Thm_Formalism_MainNotions_Gaps_LG_not_both
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c4.hex_e4.Thm_UpperTheory_Reformulated_B_Qf52_not_both


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.DstarIdxPf
open MeasureTheory Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets PI.MassDataKppVolLemmas
open scoped ENNReal
open IsDedekindDomain NumberField
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.DstarIdxPf
theorem _root_.solution (φ : ℕ → ℝ) :
    ∏ p : TypX X, φ (gOf p) = φ (D.host.g 0) ^ D.R.f * φ (D.host.g 1) ^ D.R.f := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun p : TypX X => gOf p = D.host.g 0)]
  have hiff : ∀ p : TypX X, ¬ gOf p = D.host.g 0 ↔ gOf p = D.host.g 1 := by
    intro p
    constructor
    · intro h
      have hp := (mem_typSet X.B.I.F (D.host.g 0) (D.host.g 1) (D.host.g_prime 0).ne_zero
        (D.host.g_prime 1).ne_zero p.1).1 p.2
      rcases hp with h0 | h1
      · exact absurd ((gOf_iff X 0 p).2 h0) h
      · exact (gOf_iff X 1 p).2 h1
    · intro h h'
      exact not_both X p.1 ((gOf_iff X 0 p).1 h') ((gOf_iff X 1 p).1 h)
  have h1 : ∀ p : {p : TypX X // gOf p = D.host.g 0}, φ (gOf p.1) = φ (D.host.g 0) := fun p => by
    rw [p.2]
  have h2 : ∀ p : {p : TypX X // ¬ gOf p = D.host.g 0}, φ (gOf p.1) = φ (D.host.g 1) := fun p => by
    rw [(hiff p.1).1 p.2]
  rw [Fintype.prod_congr _ _ h1, Fintype.prod_congr _ _ h2, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (typEquiv X 0), card_over X 0,
    Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans (typEquiv X 1)), card_over X 1]
end Formalism.L2.SG.Pf.DstarIdxPf
