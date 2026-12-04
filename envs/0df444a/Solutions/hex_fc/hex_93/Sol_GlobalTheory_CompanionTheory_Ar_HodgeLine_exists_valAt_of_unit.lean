-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeLine.exists_valAt_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:35:58.71967+00:00
-- url     : https://prove2.me/submissions/72a94cf2-6794-4deb-8d7c-225f601abf2b

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlagStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Theorems.hex_aa.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_valAt_unique
import Theorems.hex_3d.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_valAt_mul
import Theorems.hex_f4.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_valAt_one
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_valAt_of_mem
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_mul
import Theorems.hex_96.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_one
import Theorems.hex_5f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_unique
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLine
open scoped ComplexConjugate
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {z : Spec (CommRingCat.of ℂ) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.HodgeLine
theorem _root_.solution {a : Ω} (h : genPt ξ ⤳ centre z) (ha : unitAt ξ ⟨centre z, h⟩ a)
    (hg : IsCptGen ξ) : ∃ r : ℂ, r ≠ 0 ∧ ValAt ξ z a r := by
  obtain ⟨h0, h1, h2⟩ := ha
  obtain ⟨r, hr⟩ := valAt_of_mem (R := ℂ) (z := z) h h1
  obtain ⟨r', hr'⟩ := valAt_of_mem (R := ℂ) (z := z) h h2
  refine ⟨r, ?_, hr⟩
  rintro rfl
  have := valAt_mul hr hr'
  rw [mul_inv_cancel₀ h0, zero_mul] at this
  exact zero_ne_one (valAt_unique hg this (valAt_one h))
end GlobalTheory.CompanionTheory.Ar.HodgeLine
