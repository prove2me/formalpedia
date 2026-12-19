-- Prove2me | solution 1 for UpperTheory.GalN.V.RatioW.of_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:31:10.258309+00:00
-- url     : https://prove2.me/submissions/54eba197-05aa-46c3-a4a6-684510f1b28d

import Definitions.hex_34.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealDefs
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_a6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymmStatement
import Definitions.hex_48.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_RealOld
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.GalN.V
namespace RatioW
theorem _root_.solution {x y : WD h} (hp : ∀ g : ↥(Weil h), x.charPol g = y.charPol g) (hy : RatioW y) : RatioW x := by
  intro φ hφ α hα β hβ
  rw [WD.eig, hp] at hα hβ
  exact hy φ hφ α hα β hβ
end RatioW
end UpperTheory.GalN.V
