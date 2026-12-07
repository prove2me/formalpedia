-- Prove2me | solution 2 for GlobalTheory.KFinLinkPort.dRep_eq_dS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:58:10.675426+00:00
-- url     : https://prove2.me/submissions/ea1a29a7-3597-4f3c-bb39-d08d656a4b32

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_52.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_b7.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_smE_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.KFinLinkPort
open GlobalTheory.KFinVec
open ReciprocityTheory.ChartRestriction.DS (smD smE smE_apply isDerivedOn_smE dS dS_eq_actM actM)
open CompanionTheory.D.gk.HC (KF)
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem solution (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (X : Matrix (Fin n) (Fin n) ℂ) (w : H) :
    Formalism.L2.Theta.dRep σ X w = dS σ X w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
