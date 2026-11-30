-- Prove2me | solution 1 for GlobalTheory.LamF.letters_det_valuation_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:05:48.43013+00:00
-- url     : https://prove2.me/submissions/cfd7d501-d677-43d1-a5c2-c8d2b2fdc35d

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralOfLocalGeneratorStatement
import Definitions.hex_4f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationDetLeOneOfEntries
import Theorems.hex_95.hex_be.Thm_GlobalTheory_LamF_valuation_prod_mul_det_le
import Theorems.hex_61.hex_48.Thm_GlobalTheory_LamF_isLocGen_iff_valuation_eq
import Theorems.hex_e0.hex_06.Thm_GlobalTheory_T_lieLetter_integral_of_local_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF
namespace GlobalTheory.LamF
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] (H : Host E) (l : Level H) (c : Coeff l) (nΨ n' f : ℕ) (o : LamObj c nΨ n') (La : ℝ), LamObjGood o f La → ∀ L : LamLetters o, L.IsGood → ∀ (p : HeightOneSpectrum (𝓞 o.K₁)) (cd : o.K₁) (cl : Fin o.xB.P.g → o.K₁), IsLocGen p cd o.LamL.I → (∀ k, IsLocGen p (cl k) (L.ℓ k).I) → p.valuation o.K₁ ((∏ k, cl k) * L.U.det) ≤ p.valuation o.K₁ cd := by
  intro E _ _ _ _ H l c nΨ n' f o La ho L hL p cd cl hcd hcl
  obtain ⟨M, hM, hdet⟩ := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p
  have hv : p.valuation o.K₁ M.det = p.valuation o.K₁ cd := by
    rw [(isLocGen_iff_valuation_eq p _ _).1 hdet, (isLocGen_iff_valuation_eq p _ _).1 hcd]
  rw [← hv]
  exact valuation_prod_mul_det_le _ L.U M cl hdet.1 fun k m =>
    GlobalTheory.T.lieLetter_integral_of_local_generator E H l c nΨ n' f o La ho L hL p M hM k (cl k) (hcl k) m
end GlobalTheory.LamF
