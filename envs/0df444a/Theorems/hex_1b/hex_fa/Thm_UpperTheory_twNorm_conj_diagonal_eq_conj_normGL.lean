-- Prove2me | Theorems.hex_1b.hex_fa.Thm_UpperTheory_twNorm_conj_diagonal_eq_conj_normGL
-- name    : UpperTheory.twNorm_conj_diagonal_eq_conj_normGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:52:05.266644+00:00
-- url     : https://prove2.me/theorems/1bfaa940-01b4-596a-a5bf-8cc5ff58b8aa
-- title:
--   Upper Theory: tw Norm conj diagonal eq conj norm GL
-- statement:
--   The Upper Theory construction uses the tw Norm conj diagonal eq conj norm GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/TwNormConjDiagonalEqConjNormGL.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/TwNormConjDiagonalEqConjNormGL.lean#L74-L82

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_4c.hex_e0.Def_Development_AutomorphicArithmetic_AdelicQuotients_TwNormConjDiagonalEqConjNormGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing TensorProduct

theorem UpperTheory.twNorm_conj_diagonal_eq_conj_normGL :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (n : ℕ) (δ : GL (Fin n) E) (x : AdelicGLn.AdelicGL E n),
        twNorm (G := AdelicGLn.AdelicGL E n) (mapGL n (galAd σ)) (Module.finrank F E) (x⁻¹ * AdelicGLn.diagonal E n δ * mapGL n (galAd σ) x) =
          x⁻¹ * AdelicGLn.diagonal E n (normGL σ δ) * x := by sorry
