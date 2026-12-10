-- Prove2me | Theorems.hex_2c.hex_f5.Thm_GlobalTheory_SquareAlg_aPlus_boxT
-- name    : GlobalTheory.SquareAlg.aPlus_boxT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:18:37.573452+00:00
-- url     : https://prove2.me/theorems/2cf59409-72a7-5c79-940b-5a9387eca51e
-- title:
--   Square Alg: a Plus box T
-- statement:
--   The Square Alg construction uses the a Plus box T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RouteDatumMemAlgebraicVectorsGridFrames.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RouteDatumMemAlgebraicVectorsGridFrames.lean#L66-L79

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_e4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEq
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.SquareAlg
open GlobalTheory.MixModel GlobalTheory.FockAdjoint
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S X V H : HSp D} (o : OrthDec X V H) (A : Fr S) (BX : Fr X) (BV : Fr V) (BH : Fr H)

theorem GlobalTheory.SquareAlg.aPlus_boxT (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (τ : D.what₂.Tau)
    (hV : o.qA.map (tauE D τ) * BX.cart τ = BV.cart τ * o.qA.map (tauE D τ))
    (hH : o.qB.map (tauE D τ) * BX.cart τ = BH.cart τ * o.qB.map (tauE D τ))
    (z : Matrix (Fin X.rank) (Fin S.rank) ℂ) {f : WO S V → ℂ} {g : WO S H → ℂ} (hf : IsThetaFunO ψ S V f)
    (hg : IsThetaFunO ψ S H g) :
    aPlus (heisO ψ S X) θ τ (cplxO (A.cart τ) (BX.cart τ)) z (o.boxT S f g) =
      o.boxT S (aPlus (heisO ψ S V) θ τ (cplxO (A.cart τ) (BV.cart τ)) (o.qA.map (tauE D τ) * z) f) g +
        o.boxT S f (aPlus (heisO ψ S H) θ τ (cplxO (A.cart τ) (BH.cart τ)) (o.qB.map (tauE D τ) * z) g) := by sorry
