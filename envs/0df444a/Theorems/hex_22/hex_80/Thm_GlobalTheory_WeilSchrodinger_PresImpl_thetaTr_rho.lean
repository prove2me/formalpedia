-- Prove2me | Theorems.hex_22.hex_80.Thm_GlobalTheory_WeilSchrodinger_PresImpl_thetaTr_rho
-- name    : GlobalTheory.WeilSchrodinger.PresImpl.thetaTr_rho
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:34:21.274212+00:00
-- url     : https://prove2.me/theorems/2280dc26-97fe-577e-98ab-c9f90e4657f0
-- title:
--   Pres Impl: theta Tr rho
-- statement:
--   The Pres Impl construction uses the theta Tr rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryPartnerDiag.lean#L49-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryPartnerDiag.lean#L49-L66

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_77.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairOfTransposedGramInverseGramStatement
import Definitions.hex_6f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticFormEqOrientedHomSymplecticFormStatement
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOperatorMemAdelicSchwartzStdCharStatement
import Definitions.hex_3e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValuesStatement
import Definitions.hex_5b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunctionThetaTransformRationalDarbouxStatement
import Definitions.hex_bd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiag
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodinger GlobalTheory.WeilSchrodinger.PresImpl
variable {D : D7}

theorem GlobalTheory.WeilSchrodinger.PresImpl.thetaTr_rho (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) {JA : Matrix (Fin T.rank) (Fin T.rank) D.host.E}
    {JB : Matrix (Fin S.rank) (Fin S.rank) D.host.E} {ξ : AF D.host.F ⊗[D.host.F] D.host.E}
    (hs : ∀ x y : Formalism.IndefR.Datum.WO S T,
      GlobalTheory.WeilM.symp (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) ξ (incM D.host.F JA) (incM D.host.F JB) x y =
        Formalism.IndefR.Datum.symplO S T x y) {κ : Type} [Fintype κ]
    (co : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) ξ (incM D.host.F JA) (incM D.host.F JB)) κ)
    (w : Formalism.IndefR.Datum.WO S T) (φ : (κ → AF D.host.F) → ℂ) :
    thetaTr D.host.F co ψ (co.rho ψ w φ) = Formalism.IndefR.Datum.heisO ψ S T w (thetaTr D.host.F co ψ φ) := by sorry
