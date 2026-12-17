-- Prove2me | Theorems.hex_14.hex_3a.Thm_GlobalTheory_T_toroidal_split_torus_basis
-- name    : GlobalTheory.T.toroidal_split_torus_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:48.327345+00:00
-- url     : https://prove2.me/theorems/143acac8-4417-5659-aa96-1801e66a2182
-- title:
--   T: toroidal split torus basis
-- statement:
--   The T construction uses the toroidal split torus basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalSplitTorusBasisStatement.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalSplitTorusBasisStatement.lean#L14-L21

import Mathlib
import Definitions.hex_ac.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalSplitTorusBasis
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_05.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalSplitTorusBasisStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_13.hex_87.Thm_GlobalTheory_HalfGeo_gram
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.HalfGeo
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.toroidal_split_torus_basis : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
    (K : Type) [Field K] [CharZero K] (ξ₀ : Sp K ⟶ Xo.XF c) (q : ℕ), q ≠ 0 → (∃ ζ : K, IsPrimitiveRoot ζ q) →
    SplitK Z.t (ξ₀ ≫ Z.j) q → ∀ (N : ℕ) (b : Module.Basis (Fin N) ℤ Dw.La),
    ∃ (s : Fin N → (Over.mk ξ₀ ⟶ Z.oF.t.G)) (ζ : Kˣ), IsPrimitiveRoot ζ q ∧ IsGram Z.oF.t q s ζ (GlobalTheory.EqHalf.gram Dw b) ∧
      (∀ a : Over.mk ξ₀ ⟶ Z.oF.t.G, a ^ q = 1 → ∃ n : Fin N → ℕ, a = ∏ m, s m ^ n m) ∧
      (∀ (α : 𝓞 E) (m : Fin N), s m ≫ Z.oF.t.act.act α = ∏ m', s m' ^ GlobalTheory.EqHalf.latMat Dw b α m' m) := by sorry
