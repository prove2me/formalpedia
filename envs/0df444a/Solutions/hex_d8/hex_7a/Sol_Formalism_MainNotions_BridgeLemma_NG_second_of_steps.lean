-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.NG_second_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:50.983993+00:00
-- url     : https://prove2.me/submissions/365f8135-d7fe-43ac-9b3c-9e9b748f8fc4

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_6d.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_mu_nonneg
import Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_wt_nonneg
import Theorems.hex_ba.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_massS_nonneg
import Theorems.hex_c6.hex_42.Thm_Formalism_MainNotions_BridgeLemma_norm_amp_le
import Theorems.hex_26.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_amp_split
import Theorems.hex_47.hex_96.Thm_Formalism_MainNotions_BridgeLemma_sumSq_eq
import Theorems.hex_a6.hex_96.Thm_Formalism_MainNotions_BridgeLemma_nn_eq
import Theorems.hex_aa.hex_41.Thm_Formalism_MainNotions_BridgeLemma_rpow_exp
import Theorems.hex_6c.hex_47.Thm_Formalism_HermitianLatticeCounting_Final_S4_assemblyNG2
import Theorems.hex_db.hex_be.Thm_Formalism_HermitianLatticeCounting_P_S4aux_Part2_assemblyNG2
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {k : ℕ} {R : Reps P} {d0 : Datum P} {c : ℕ} {S : Term V M r → Prop}
    (X : NGSteps2 k R d0 c S) :
    sumSq R d0 S ≤ ENNReal.ofReal (P.Hp ^ ((nongenericConstantNoGain c : ℝ) * ((r : ℝ) + 1) ^ 2)) * nn R d0 := by
  let _ := X.fin
  have hnn : 0 ≤ ∑ d : X.Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1 :=
    Finset.sum_nonneg (fun d _ => mul_nonneg (wt_nonneg _ _) (tsum_nonneg (fun _ => mu_nonneg _)))
  have key := (Formalism.HermitianLatticeCounting.Final.S4.assemblyNG2 c).choose_spec k ((r + 1) ^ 2) P.Hp _ X.Ds X.Ty
    (fun d => Datum.wt d0 d.1.1) (fun τ d => amp R d.1.1 (fun t => S t ∧ X.typ t = τ))
    (fun τ d => massS R d.1.1 (fun t => S t ∧ X.typ t = τ)) X.be X.I X.H1 hnn (fun d => wt_nonneg _ _) X.card X.be1 X.I0
    X.Ibe (fun τ d => massS_nonneg _ _ _) X.c2 X.c1 (fun τ d => norm_amp_le X.om1 R _ (X.summ d.1) _)
  rw [sumSq_eq R d0 X.Ds X.off, nn_eq R d0 X.Ds X.off X.summ, ← ENNReal.ofReal_mul (by have := X.H1; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_exp]
  refine le_trans (le_of_eq ?_) key
  exact Finset.sum_congr rfl (fun d _ => by rw [amp_split X.om1 R d.1.1 (X.summ d.1) S X.typ])
end Formalism.MainNotions.BridgeLemma
