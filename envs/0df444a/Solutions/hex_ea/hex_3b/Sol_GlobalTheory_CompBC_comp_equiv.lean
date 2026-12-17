-- Prove2me | solution 1 for GlobalTheory.CompBC.comp_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:46:01.306902+00:00
-- url     : https://prove2.me/submissions/9334194f-d11a-41bc-92d7-b9c44eabeadc

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_87.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverComplexModelsComponentsIsometriesDegre
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_89.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldBaseChangePullbackStatement
import Definitions.hex_42.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValues
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CompBC_surj_open
import Theorems.hex_f3.hex_36.Thm_GlobalTheory_CompBC_exists_compEquiv
import Theorems.hex_b9.hex_21.Thm_GlobalTheory_CompBC_isPullback_pF
import Theorems.hex_23.hex_8c.Thm_GlobalTheory_CompBC_finite_incF
import Theorems.hex_ae.hex_b5.Thm_GlobalTheory_CompBC_preimage_irr
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompBC
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l}
namespace GlobalTheory.CompBC
theorem _root_.solution (hle : c.F ≤ c'.F) (hac : FnAlgClosed Xo c) :
    ∃ eC : Comp Xo c ≃ Comp Xo c', ∀ Z, ((eC Z : Set (Xo.XF c'))) = pF Xo hle ⁻¹' (Z : Set (Xo.XF c)) := by
  letI : Algebra c.F c'.F := (incF c c' hle).toAlgebra
  have hs : Function.Surjective (pF Xo hle) := by
    haveI : Module.Finite c.F c'.F := finite_incF hle
    exact (surj_open c.F c'.F _ _ _ _ _ (isPullback_pF hle)).1
  exact exists_compEquiv _ (pF Xo hle).continuous hs fun Z hZ => preimage_irr hle hac ⟨Z, hZ⟩
end GlobalTheory.CompBC
