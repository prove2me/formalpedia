-- Prove2me | Theorems.hex_09.hex_ba.Thm_UpperTheory_theta_transform_fock_model_eq_of_standard_char
-- name    : UpperTheory.theta_transform_fock_model_eq_of_standard_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:45:49.779517+00:00
-- url     : https://prove2.me/theorems/09badc37-fd39-5130-9354-2095e677e0b6
-- title:
--   Upper Theory: theta transform fock model eq of standard char
-- statement:
--   The Upper Theory construction uses the theta transform fock model eq of standard char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaTransformFockModelEqOfStandardChar.lean#L134-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaTransformFockModelEqOfStandardChar.lean#L134-L161

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponent
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_bc.hex_6d.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaTransformFockModelEqOfStandardChar
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.theta_transform_fock_model_eq_of_standard_char :
    ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsStdChar D ψ (-1) → IsInfFam θ →
        ∀ (ε : Bool) (M X : HSp D) (k : ℕ) (hk : k = X.rank) (Xs : Spc D.host.F D.host.E M.rank) (Ws : Spc D.host.F D.host.E k)
        (Mo : Model D.sp.cm.sig Xs Ws), Xs.J = GlobalTheory.RealDict.sgE (D := D) ε • M.gram →
        Ws.J = D.host.xi0 • (X.gramᵀ).submatrix (finCongr hk) (finCongr hk) → Mo.IsGood ψ →
        ∀ (A : GlobalTheory.ChainFr.Fr M) (B : GlobalTheory.ChainFr.Fr X) (τ : ∀ w : InfinitePlace D.host.F, EmbOver D.host.E w),
        (∀ w, ∃ t, (∀ x, (τ w).1 x = conj (tauE D t x)) ∧ Xs.θ w = (if ε then 1 else -1 : ℂ) • A.cart t ∧
          Ws.θ w = ((B.cart t).submatrix (finCongr hk) (finCongr hk)).map conj) →
        ∀ (f₀ : SInf D.host.F (Fin M.rank × Fin k)) (φ : ∀ v : Pl D.host.F, (Fin M.rank × Fin k → Fv D.host.F v) → ℂ), f₀ ≠ 0 →
        (∀ v, φ v ∈ GlobalTheory.WeilM.SB _) → (∀ᶠ v in Filter.cofinite, φ v = Mo.vac v) → (∀ v, φ v ≠ 0) →
        GlobalTheory.SquareComm.IsFinF ψ θ ε A B (GlobalTheory.TripleRead.thO Mo ψ (GlobalTheory.Grid.sgn ε M).gram (finCongr hk) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ φ)) →
        ∃ Φ : PolF D X.rank M.rank →ₗ[ℂ] SInf D.host.F (Fin M.rank × Fin k), LinearMap.range Φ = Mo.Pol ψ τ ∧
          ∀ P, GlobalTheory.TripleRead.thO Mo ψ (GlobalTheory.Grid.sgn ε M).gram (finCongr hk) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (Φ P) φ) =
            GlobalTheory.SquareComm.fockF ψ θ ε A B
              (GlobalTheory.TripleRead.thO Mo ψ (GlobalTheory.Grid.sgn ε M).gram (finCongr hk) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ φ)) P := by sorry
