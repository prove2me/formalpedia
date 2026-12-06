-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.UV.coh_twistZ_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:45.27952+00:00
-- url     : https://prove2.me/submissions/c9e6ef44-f4e0-4af3-a491-5a4cbc1a1e8d

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_47.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SumNegOnePowFinrankEqZero
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_7e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSectionsAllAffinesOfCoverStatement
import Definitions.hex_ec.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsEventuallyGenerateStatement
import Definitions.hex_72.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequenceStatement
import Definitions.hex_73.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherian
import Theorems.hex_06.hex_18.Thm_GlobalTheory_QCoh_isZero_iff_forall_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV
namespace GlobalTheory.CompanionTheory.GE.UV
theorem _root_.solution {X : Scheme.{0}} (H : ReciprocityTheory.ChartRestriction.G.Semi.LB X) (hH : H.IsLB)
    (F : X.Modules) [F.IsQuasicoherent] (h : ∀ U : X.affineOpens, Subsingleton Γ(F, U)) (n : ℤ) (q : ℕ) :
    Subsingleton (GlobalTheory.coh (GlobalTheory.twistZ F H n) q) := by
  have hz : IsZero F := (GlobalTheory.QCoh.isZero_iff_forall_affine).2 fun U hU => h ⟨U, hU⟩
  have hz' : IsZero (GlobalTheory.twistZ F H n) := (GlobalTheory.twistFunctor (GlobalTheory.lbZPow H n)).map_isZero hz
  exact GlobalTheory.cohOn.subsingleton_of_isZero hz' ⊤ q
end GlobalTheory.CompanionTheory.GE.UV
