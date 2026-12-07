-- Prove2me | solution 1 for GlobalTheory.FockKill.gen_aPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:35.848373+00:00
-- url     : https://prove2.me/submissions/cb7c35fb-c2c7-486b-8bca-e3d059b67587

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroupStatement
import Definitions.hex_ac.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowersStatement
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_79.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorMixedLaplacianKilledLoweringKilled
import Theorems.hex_9a.hex_64.Thm_GlobalTheory_FockKill_gen_dRho
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_FockIndep_aPlus_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.FockKill
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis
open scoped Real Classical
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {θ : InfFam D} {τ : D.what₂.Tau}
variable {s X : Matrix (Fin T.rank) (Fin T.rank) ℂ} {GX GY : Module.End ℂ (WO S T → ℂ)}
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hX : IsGen ψ om θ τ X GX)
  (hY : IsGen ψ om θ τ (Complex.I • (s * X)) GY)
include hψ hθ hX hY
namespace GlobalTheory.FockKill
theorem _root_.solution (τ' : D.what₂.Tau) (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
    (u : Matrix (Fin T.rank) (Fin S.rank) ℂ) {g : WO S T → ℂ} (hg : IsThetaFunO ψ S T g) :
    (GX + Complex.I • GY) (aPlus (heisO ψ S T) θ τ' J u g) =
      aPlus (heisO ψ S T) θ τ' J u ((GX + Complex.I • GY) g) +
        ((fockScale D τ' : ℂ)⁻¹ * (if τ' = τ then (1 : ℂ) else 0)) • (annih (heisO ψ S T) θ τ (cplxO 1 s) (X * u) g +
          (-Complex.I) • annih (heisO ψ S T) θ τ (cplxO 1 s) (X * J u) g) := by
  rw [aPlus_eq, aPlus_eq, map_smul, map_add, map_smul, gen_dRho hψ hθ hX hY _ _ hg, gen_dRho hψ hθ hX hY _ _ hg]
  module
end GlobalTheory.FockKill
