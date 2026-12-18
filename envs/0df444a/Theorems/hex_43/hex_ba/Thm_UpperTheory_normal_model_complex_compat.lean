-- Prove2me | Theorems.hex_43.hex_ba.Thm_UpperTheory_normal_model_complex_compat
-- name    : UpperTheory.normal_model_complex_compat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:54:51.093971+00:00
-- url     : https://prove2.me/theorems/43bac3f5-197f-51f1-ad77-bef4458b4979
-- title:
--   Upper Theory: normal model complex compat
-- statement:
--   The Upper Theory construction uses the normal model complex compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/NormalModelComplexCompat.lean#L171-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/NormalModelComplexCompat.lean#L171-L239

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_73.hex_54.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationNormSumExtensions
import Definitions.hex_52.hex_1a.Def_Development_AutomorphicArithmetic_DivisorFrames_PlaceDegreeResidueFormula
import Definitions.hex_3c.hex_f5.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationSubringUniqueOfPrime
import Definitions.hex_21.hex_2e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsApproximationValuations
import Definitions.hex_1e.hex_41.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingCountExtensions
import Definitions.hex_18.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_CountableFunctionFieldFiniteType
import Definitions.hex_cf.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderEqValuationCodimOne
import Definitions.hex_65.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderCodimOneFiniteMap
import Definitions.hex_a3.hex_61.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompat
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.ValCount
open scoped Classical

theorem UpperTheory.normal_model_complex_compat :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime], (p : 𝓞 F) ∈ v.asIdeal → ∀ (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (b : 𝓞 F →+* O), IsUp v ε O b → ∀ (σ : F' →+* ℂ) (Q : TrueGeo.Model Y) [IsIntegral Q.X] [IsLocallyNoetherian Q.X], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Q.X → ∀ (J : Type) [Fintype J] (T : J → Vert.Model O), (∀ j, GlobalTheory.IsNormalScheme (T j).X) → (∀ j, (T j).relDim = Y.dim) → ∀ (μ : ∀ j, Match Y b (T j)) (g : ∀ j, (T j).X ⟶ Q.X) (hg : ∀ j, g j (genericPoint (T j).X) ⤳ genericPoint Q.X), (∀ j, Extends (μ j) Q (g j)) → ∀ n : ℕ, 0 < n → Count μ ε σ n → ∀ η : Q.X, (Q.p η).asIdeal = v.asIdeal → Order.coheight η = 1 → ∀ a : Q.X.functionField, a ≠ 0 → placeDeg p v * ∑ j, ((∑ᶠ ζ : (T j).X, if g j ζ = η then Scheme.ord (SmallSec.fnMap (g j) (hg j) a) ζ * ((g j).residueDegree ζ : ℤ) else 0 : ℤ) : ℝ) = (n : ℝ) * ((ramIdx O p : ℝ) * (resDeg O p : ℝ)) * (Scheme.ord a η : ℝ) := by sorry
