-- Prove2me | Theorems.hex_1c.hex_df.Thm_GlobalTheory_CompanionTheory_GL2Factorization_SphericalWhittakerDualGL2_long_weyl2_mul_diagonal_two
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2.long_weyl2_mul_diagonal_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:05.721492+00:00
-- url     : https://prove2.me/theorems/1cdf4a8a-8f0f-50e3-9fb2-fb40631f1022
-- title:
--   Spherical Whittaker Dual GL2: long weyl2 mul diagonal two
-- statement:
--   The Spherical Whittaker Dual GL2 construction uses the long weyl2 mul diagonal two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2LongWeylDual.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShintaniFormulaGL2LongWeylDual.lean#L28-L32

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_aa.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2LongWeylDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GL2Factorization.SphericalWhittakerDualGL2.long_weyl2_mul_diagonal_two (p q : Fˣ) : (GL2LocalData.w2 : GL (Fin 2) F) * d2 p q = d2 q p * GL2LocalData.w2 := by sorry
