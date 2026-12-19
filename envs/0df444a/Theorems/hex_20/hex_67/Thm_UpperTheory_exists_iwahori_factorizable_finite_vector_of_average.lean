-- Prove2me | Theorems.hex_20.hex_67.Thm_UpperTheory_exists_iwahori_factorizable_finite_vector_of_average
-- name    : UpperTheory.exists_iwahori_factorizable_finite_vector_of_average
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:54:13.890664+00:00
-- url     : https://prove2.me/theorems/20670b5b-d227-57fa-a76f-13389b965a98
-- title:
--   Upper Theory: exists iwahori factorizable finite vector of average
-- statement:
--   The Upper Theory construction uses the exists iwahori factorizable finite vector of average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsIwahoriFactorizableFiniteVectorOfAverage.lean#L170-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsIwahoriFactorizableFiniteVectorOfAverage.lean#L170-L244

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_38.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_46.hex_2b.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsOpenSubgroupRightInvariantFiniteAdelicGL
import Definitions.hex_d4.hex_30.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsIwahoriFactorizableFiniteVectorOfAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped ComplexConjugate

theorem UpperTheory.exists_iwahori_factorizable_finite_vector_of_average :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (n : ℕ), 0 < n → ∀ (q : Pl F) (w₀ : PlacesOver E q) (L : Loc σ n q w₀) (β : TI E n),
          ∃ e : TF E n, (∀ x, tens β e x = avg (tensE (onInf β) L.φ) x) ∧
            (∃ U : Subgroup (AdelicGLn.FiniteAdelicGL E n), IsOpen (U : Set (AdelicGLn.FiniteAdelicGL E n)) ∧ ∀ u ∈ U, ∀ h, e (h * u) = e h) ∧
            ∀ w : PlacesOver E q, ∃ r : AdelicGLn.FiniteAdelicGL E n → ℂ, Free w.1 r ∧
              ∀ x, e x = r x * (GLnLocal.iwahori (w.1.adicCompletion E) n : Set (GL (Fin n) (w.1.adicCompletion E))).indicator 1 (cf w.1 x) := by sorry
