-- Prove2me | solution 1 for GlobalTheory.AdSpan.Refock.aPlusAll_reF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:37:03.445477+00:00
-- url     : https://prove2.me/submissions/2a93f721-e10e-4389-8c1a-56e987d88d86

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
import Theorems.hex_12.hex_62.Thm_GlobalTheory_AdSpan_Refock_aPlus_reF
import Theorems.hex_77.hex_6e.Thm_GlobalTheory_AdSpan_Refock_unitMap_re
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.Refock
variable {D : D7} {S T : HSp D} (b : Module.Basis (Fin S.rank) D.host.E S.V)
namespace GlobalTheory.AdSpan.Refock
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {θ : InfFam D} (hθ : IsInfFam θ)
    (sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ)
    (k : FVar D T.rank S.rank) (g : WO S T → ℂ) :
    aPlusAll (heisO ψ (reS S b) T) θ (fun τ => cplxO 1 (sT τ)) (fun τ => (frPinv S b).map (tauE D τ) * BS τ) BT k
        (reF S T b g) = reF S T b (aPlusAll (heisO ψ S T) θ (fun τ => cplxO 1 (sT τ)) BS BT k g) :=
  (congrArg (fun w => aPlus (heisO ψ (reS S b) T) θ k.1 (cplxO 1 (sT k.1)) w (reF S T b g))
    (unitMap_re b k.1 (BS k.1) (BT k.1) k.2.1 k.2.2)).trans
    (aPlus_reF b ψ hθ k.1 (sT k.1) (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g)
end GlobalTheory.AdSpan.Refock
