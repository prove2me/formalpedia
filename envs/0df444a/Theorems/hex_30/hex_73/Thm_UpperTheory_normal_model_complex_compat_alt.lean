-- Prove2me | Theorems.hex_30.hex_73.Thm_UpperTheory_normal_model_complex_compat_alt
-- name    : UpperTheory.normal_model_complex_compat_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:06:45.089524+00:00
-- url     : https://prove2.me/theorems/30731d61-1199-5902-a297-b336eb517b5b
-- title:
--   Upper Theory: normal model complex compat alt
-- statement:
--   The Upper Theory construction uses the normal model complex compat alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/NormalModelComplexCompatAlt.lean#L220-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/NormalModelComplexCompatAlt.lean#L220-L249

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNormalVerticalModel
import Definitions.hex_2c.hex_a4.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalModelMatchCompat
import Definitions.hex_3a.hex_d9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitAtPowDivFnMapOfReadsOfGReads
import Definitions.hex_6b.hex_8d.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalDegreeRationalSection
import Definitions.hex_77.hex_46.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalModelDimensionMatch
import Definitions.hex_a3.hex_61.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompat
import Definitions.hex_05.hex_91.Def_Development_AutomorphicArithmetic_DivisorFrames_PullClassRationalPower
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegSmulPower
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullback
import Definitions.hex_d9.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_NormalModelComplexCompatAlt
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.normal_model_complex_compat_alt :
    ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime], (p : 𝓞 F) ∈ v.asIdeal → ∀ (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (b : 𝓞 F →+* O), IsUp v ε O b → ∀ (σ : F' →+* ℂ) (Q : TrueGeo.Model Y) [IsIntegral Q.X] [IsLocallyNoetherian Q.X], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Q.X → ∀ (d : ℕ), Y.dim = d → ∀ (m : ℕ) (M : LB Q.X) (hM : M.IsLB) (r : M.ι → Q.X.functionFieldˣ) (hr : IsRatSec M r) (l₀ : Ext v → AlgPt Y → ℝ), GReads Q v M r (fun e y => (m : ℝ) * l₀ e y) → ∀ (N : Fin d → LB Q.X), (∀ k, (N k).IsLB) → ∀ (s : ∀ k, (N k).ι → Q.X.functionFieldˣ) (l : Fin d → Ext v → AlgPt Y → ℝ), (∀ k, GReads Q v (N k) (s k) (fun e y => (m : ℝ) * l k e y)) → ∀ (J : Type) [Fintype J] (B : J → Vert.Model O), (∀ j, GlobalTheory.IsNormalScheme (B j).X) → (∀ j, (B j).relDim = d) → ∀ (μ : ∀ j, Match Y b (B j)) (n : ℕ), 0 < n → Count μ ε σ n → ∀ (P : ∀ j, VertDiv (B j)) (t : ∀ j, (P j).M.ι → (B j).X.functionFieldˣ), (∀ j, IsSecOf (P j) (t j)) → (∀ j, Reads (μ j) v (P j).M (t j) l₀) → ∀ (L : ∀ j, Fin d → LB (B j).X) (hL : ∀ j k, (L j k).IsLB) (u : ∀ j k, (L j k).ι → (B j).X.functionFieldˣ), (∀ j k, Reads (μ j) v (L j k) (u j k) (l k)) → (m : ℝ) ^ (d + 1) * placeDeg p v * ∑ j, (((B j).capDeg_vp p (Vert.Model.toQ (P j).cls) (∏ k, Vert.c1 (L j k) (hL j k)) : ℚ) : ℝ) = (n : ℝ) * ∑ᶠ z : Q.X, if (Q.p z).asIdeal = v.asIdeal then (((divOfRatSec hM hr).mult z * pdeg p N z : ℤ) : ℝ) else 0 := by sorry
