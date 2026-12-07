-- Prove2me | Theorems.hex_31.hex_39.Thm_GlobalTheory_WeilUnitaryTransport_theta_smooth
-- name    : GlobalTheory.WeilUnitaryTransport.theta_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:29:53.29168+00:00
-- url     : https://prove2.me/theorems/3139a9c7-1d91-5bdb-a3b8-65271113a614
-- title:
--   Weil Unitary Transport: theta smooth
-- statement:
--   The Weil Unitary Transport construction uses the theta smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumIsUnitaryAdelicSchwartz.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumIsUnitaryAdelicSchwartz.lean#L67-L77

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_6a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionIntertwinesWeilUpToCharacter
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_98.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairPartnerInverseTransposeStatement
import Definitions.hex_9f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariantStatement
import Definitions.hex_5a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformFixedBySmallFiniteHeisenbergStatement
import Definitions.hex_55.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformAdelicSchwartzStatement
import Definitions.hex_ac.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformAdelicSchwartzRealDirectioStatement
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
import Definitions.hex_28.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDarbouxTransfersHaarFundamentalDomainStatement
import Definitions.hex_7a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumIsUnitaryAdelicSchwartz
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilUnitaryTransport

theorem GlobalTheory.WeilUnitaryTransport.theta_smooth : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (S T : HSp D) (JA : Matrix (Fin T.rank) (Fin T.rank) D.host.E) (JB : Matrix (Fin S.rank) (Fin S.rank) D.host.E)
      (ξ : AF D.host.F ⊗[D.host.F] D.host.E), JA = T.gramᵀ →
      ξ • incM D.host.F JB = incM D.host.F (D.host.xi0 • S.gram⁻¹) →
      ∀ (κ : Type) [Fintype κ]
        (co : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) ξ (incM D.host.F JA) (incM D.host.F JB)) κ),
        (∀ x : Matrix (Fin T.rank) (Fin S.rank) D.host.E, ∃ y z : κ → D.host.F,
          co.e (incM D.host.F x) = (fun i => algebraMap D.host.F (AF D.host.F) (y i), fun i => algebraMap D.host.F (AF D.host.F) (z i))) →
        ∀ Φ ∈ GlobalTheory.WeilM.schA D.host.F κ, ∀ (k : ℕ) (L : (Fin k → ℝ) →+ Formalism.IndefR.Datum.WO S T), Continuous L →
          (∀ t, (L t).map (finPart D) = 0) → ∀ w, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => GlobalTheory.WeilSchrodinger.thetaTr D.host.F co ψ Φ (w + L t) := by sorry
