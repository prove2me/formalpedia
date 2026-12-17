-- Prove2me | Theorems.hex_43.hex_89.Thm_UpperTheory_colMinor_mul_triangular
-- name    : UpperTheory.colMinor_mul_triangular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:54:15.845571+00:00
-- url     : https://prove2.me/theorems/4389eb29-ad66-5189-b0e1-05493388f1f3
-- title:
--   Upper Theory: col Minor mul triangular
-- statement:
--   The Upper Theory construction uses the col Minor mul triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ColMinorMulTriangular.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ColMinorMulTriangular.lean#L10-L34

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_1d.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_ColMinorMulTriangular
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame

theorem UpperTheory.colMinor_mul_triangular :
    ∀ (K : Type) [CommRing K] (n r : ℕ) (X : Matrix (Fin n) (Fin r) K) (T : Matrix (Fin r) (Fin r) K), T.BlockTriangular id → ∀ (k : ℕ) (hk : k ≤ r) (σ : Fin k → Fin n), colMinor (X * T) k hk σ = colMinor X k hk σ * ∏ i : Fin k, T (Fin.castLE hk i) (Fin.castLE hk i) := by sorry
