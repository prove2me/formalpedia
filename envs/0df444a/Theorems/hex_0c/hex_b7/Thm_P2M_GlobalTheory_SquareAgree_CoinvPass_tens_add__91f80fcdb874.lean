-- Prove2me | Theorems.hex_0c.hex_b7.Thm_P2M_GlobalTheory_SquareAgree_CoinvPass_tens_add__91f80fcdb874
-- name    : P2M_GlobalTheory_SquareAgree_CoinvPass_tens_add__91f80fcdb874
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:59.357743+00:00
-- url     : https://prove2.me/theorems/0cb7b43d-6ddc-53f6-87ce-617e34467091
-- title:
--   P2 M Global Theory Square Agree Coinv Pass tens add  91f80fcdb874: P2 M Global Theory Square Agree Coinv Pass tens add  91f80fcdb874
-- statement:
--   The P2 M Global Theory Square Agree Coinv Pass tens add  91f80fcdb874 construction uses the P2 M Global Theory Square Agree Coinv Pass tens add  91f80fcdb874 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjUInvMemGfC.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjUInvMemGfC.lean#L40-L43

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_14.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateUnitaryAdelicIsoMapHaarAndFundamentalDo
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjUInvMemGfC
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree GlobalTheory.SquareAgree.CoinvPass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n} {Wd : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d}

theorem P2M_GlobalTheory_SquareAgree_CoinvPass_tens_add__91f80fcdb874 (v₁ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (a b : (Fin n × Fin d → Fv F v₁) → ℂ) (r : (Fin n × Fin d → AF F) → ℂ) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.tens (evFin F v₁) (a + b) r =
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.tens (evFin F v₁) a r + GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.tens (evFin F v₁) b r := by sorry

alias «GlobalTheory».«SquareAgree».«CoinvPass».«tens_add'» := P2M_GlobalTheory_SquareAgree_CoinvPass_tens_add__91f80fcdb874
