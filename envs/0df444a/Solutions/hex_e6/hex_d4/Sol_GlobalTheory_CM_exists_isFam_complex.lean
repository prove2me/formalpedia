-- Prove2me | solution 1 for GlobalTheory.CM.exists_isFam_complex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:36:16.52837+00:00
-- url     : https://prove2.me/submissions/e2095f73-882c-4cb4-9953-3f7087f7d76a

import Theorems.hex_b8.hex_37.Thm_GlobalTheory_T_cmCurve_lie_character_of_adjoinGenerator
import Theorems.hex_e1.hex_33.Thm_GlobalTheory_CM_FamPairing_isFam_of_isHomFamily
import Theorems.hex_11.hex_13.Thm_GlobalTheory_CM_exists_hermitianPairing_eq_im_mul_pureType
import Theorems.hex_34.hex_1b.Thm_GlobalTheory_PureType_exists_isHomFamily_complex
import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_2a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGeneratorStatement
import Definitions.hex_59.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplexStatement
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem solution : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n) (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (ω : ℂ) (C : Ell H ℂ ω) (u₀ : HolUnif C.P.A C.P.L C.P.g) (c : ℂ) (T : PAT H (Sp ℂ)) (m : SABMap T.t Xo.univ.t (FU.u i Pe)) (ε : ℤˣ) (h : (FU.Di i).La → (FU.Di i).La → OK H), PureType.IsThetaUnif u₀ → c ≠ 0 → PureType.IsQuadLattice u₀.Λ H.d c → 0 < ((ε : ℤ) : ℝ) * ω.im → IsKForm (FU.Di i) ε h →
  ∃ ψ : PureType.lat hP (2 * ω - 1) → (C.P.A ⟶ T.t.G), IsFam C T h _ ψ ∧ ∀ a (z : ℂ), (u₀.ex (fun _ => c * z) ≫ ψ a).left ≫ m.φ = (FU.ex i Pe (z • Pe a)).left := by
  intro hT laws E _ _ _ H D l Xo g ty FU i Pe hP ω C u₀ c T m ε h hu hc hΛ hsign hk
  obtain ⟨τ, hτ, -⟩ := GlobalTheory.T.cmCurve_lie_character_of_adjoinGenerator E H ℂ ω C
  have hroot : 2 * H.w0 - 1 = H.rt := by rw [H.two_weight_eq_one_add_root]; ring
  have hOK : (2 * wK H - 1) ^ 2 = -(H.d : OK H) := by
    apply Subtype.ext
    change (2 * H.w0 - 1) ^ 2 = -(H.d : 𝓞 E)
    rw [hroot, H.rt_sq]
  have hρ : (2 * ω - 1) ^ 2 = -(H.d : ℂ) := by
    simpa only [map_pow, map_sub, map_mul, map_ofNat, map_one, map_neg, map_natCast, hτ] using congrArg τ hOK
  obtain ⟨ψ, hψ, hex⟩ := GlobalTheory.PureType.exists_isHomFamily_complex hT laws.weil FU i hP m u₀ C.dim hu hc hΛ hρ
  refine ⟨ψ, GlobalTheory.CM.FamPairing.isFam_of_isHomFamily hT laws E H ω C (FU.Di i) ε h T _ ψ hk ?_ (hψ C.v (C.basis.1 0)), ?_⟩
  · intro x hx hx0
    obtain ⟨r, hr, heq⟩ := GlobalTheory.CM.exists_hermitianPairing_eq_im_mul_pureType hP hx hx0
    have hpos : 0 < ((ε : ℤ) : ℝ) * (((FU.Di i).EF (H.w0 • x) x : ℤ) : ℝ) := by
      rw [heq, ← _root_.mul_assoc]
      exact mul_pos hsign hr
    exact_mod_cast hpos
  · intro a z
    simpa only [Over.comp_left, Category.assoc] using hex a z
