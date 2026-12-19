-- Prove2me | Theorems.hex_38.hex_8b.Thm_UpperTheory_exists_galois_transport_localGL_preserving_iwahori
-- name    : UpperTheory.exists_galois_transport_localGL_preserving_iwahori
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:50:10.519962+00:00
-- url     : https://prove2.me/theorems/388b6869-7fdf-5d91-908e-c5108752bf5b
-- title:
--   Upper Theory: exists galois transport local GL preserving iwahori
-- statement:
--   The Upper Theory construction uses the exists galois transport local GL preserving iwahori property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsGaloisTransportLocalGLPreservingIwahori.lean#L69-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsGaloisTransportLocalGLPreservingIwahori.lean#L69-L150

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_27.hex_ee.Def_Development_AutomorphicArithmetic_AdelicQuotients_FinAtMapGLGalAdMemIwahori
import Definitions.hex_13.hex_37.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalAdEq
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_17.hex_72.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsGaloisTransportLocalGLPreservingIwahori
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

theorem UpperTheory.exists_galois_transport_localGL_preserving_iwahori :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (n : ℕ), 0 < n → ∀ w : Pl E,
          ∃ s : GL (Fin n) (w.adicCompletion E) ≃* GL (Fin n) ((σ • w).adicCompletion E),
            (∀ g, (mapGL n (galAd σ) (finEmb E n (AdelicGLn.localEmbedding w g)) : AdelicGLn.AdelicGL E n) = finEmb E n (AdelicGLn.localEmbedding (σ • w) (s g))) ∧
            (∀ g, g ∈ GLnLocal.iwahori (w.adicCompletion E) n ↔ s g ∈ GLnLocal.iwahori ((σ • w).adicCompletion E) n) ∧
            ∀ ν : Fin n → ℤ, s (Cartan.diagPow (w.adicCompletion E) n ν) ∈ iwCoset (σ • w) ν := by sorry
