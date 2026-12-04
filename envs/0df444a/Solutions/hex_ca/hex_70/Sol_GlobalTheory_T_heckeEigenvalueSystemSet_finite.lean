-- Prove2me | solution 1 for GlobalTheory.T.heckeEigenvalueSystemSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:16:48.461856+00:00
-- url     : https://prove2.me/submissions/bd09fbc1-614c-4a95-8f93-f6abbc42d503

import Mathlib
import Definitions.hex_80.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenvalueSystemSetFinite
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenvalueSystemSetFiniteStatement
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_EigFinite_eigSet_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HeckeStdPlain → ∀ (D : D7) (μ : D.what₂.Tup) (j : ℕ) (X : MtReal D μ j) (l : ℕ) (Q : Finset (PlE D.host)) (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))), NG.HypOutside X.J X.χ B → (∀ v k (s : SplitPlace D.host.E), GenAt D l Q v k → IsConjPl D.host v s.w → s.v ∉ B) → (EigSet X l Q).Finite := by
  first | exact @GlobalTheory.EigFinite.eigSet_finite | exact GlobalTheory.EigFinite.eigSet_finite | (intros; apply GlobalTheory.EigFinite.eigSet_finite <;> assumption)
end _root_.GlobalTheory.T
