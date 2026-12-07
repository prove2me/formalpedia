-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SemisimpleInertia.charPol_lpTw_of_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:35:57.271172+00:00
-- url     : https://prove2.me/submissions/26c2ef12-1f42-4c25-a0a4-ae76a57c3e7a

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_91.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedCharOfCuspidalSpherical
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankEquivariantFunctionalsCongr
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_3b.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SemisimpleInertia
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.SemisimpleInertia
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace PositivityTheory.Pf1.CLGD.K.SemisimpleInertia
theorem _root_.solution (x : WD h) (s : ℝ) {t : Weil h} (ht : deg t = 0) :
    (x.lpTw s).charPol t = x.charPol t := by
  obtain ⟨n, b, rfl⟩ := x.exists_rep
  rw [WD.lpTw_mk, WD.charPol_mk, WD.charPol_mk, WDRep.tw_ρ, ht, zpow_zero, one_smul]
end PositivityTheory.Pf1.CLGD.K.SemisimpleInertia
