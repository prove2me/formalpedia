-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeTyping.integralGL_eq_KGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:40.919708+00:00
-- url     : https://prove2.me/submissions/39b8b9f4-6db6-4bf1-b85b-7d331dfdbe15

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_b9.hex_b7.Thm_GlobalTheory_CompanionTheory_SatakeTyping_integer_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.CompanionTheory.SatakeTyping
theorem _root_.solution (n : ℕ) : integralGL (w.adicCompletion E) n = KGL w n := by
  have : ∀ O : Subring (w.adicCompletion E), O = 𝒪[w.adicCompletion E] →
      Formalism.UG.GLint (Fin n) O = integralGL (w.adicCompletion E) n := by
    rintro _ rfl
    rfl
  exact (this _ (integer_eq w).symm).symm
end GlobalTheory.CompanionTheory.SatakeTyping
