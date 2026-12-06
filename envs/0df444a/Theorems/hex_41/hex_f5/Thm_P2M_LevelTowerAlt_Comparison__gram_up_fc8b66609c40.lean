-- Prove2me | Theorems.hex_41.hex_f5.Thm_P2M_LevelTowerAlt_Comparison__gram_up_fc8b66609c40
-- name    : P2M_LevelTowerAlt_Comparison__gram_up_fc8b66609c40
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:02:22.515047+00:00
-- url     : https://prove2.me/theorems/41f571f3-13ec-51f8-acb2-35825f257c15
-- title:
--   P2 M Level Tower Alt Comparison  gram up fc8b66609c40: P2 M Level Tower Alt Comparison  gram up fc8b66609c40
-- statement:
--   The P2 M Level Tower Alt Comparison  gram up fc8b66609c40 construction uses the P2 M Level Tower Alt Comparison  gram up fc8b66609c40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L34-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ProdSqrtLead.lean#L34-L89

import Mathlib
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_a5.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenOfUnit
import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X} {t' : SAB H X'}
  {f : X' ⟶ X} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {i : Ω →+* Ω'}
  {Li Li' : Type} [AddCommGroup Li] [Module Ω Li] [AddCommGroup Li'] [Module Ω' Li']

theorem P2M_LevelTowerAlt_Comparison__gram_up_fc8b66609c40 (m : SABMap t' t f) (hξ : IsCptGen ξ) (hξ' : IsCptGen ξ') (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i)
    (M : LieModel t.G ξ Li) (M' : LieModel t'.G ξ' Li') (j : Li →+ Li')
    (hpt : ∀ e, (M'.pt (j e)).left ≫ m.φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left)
    (z : Sp ℂ ⟶ X') (hq : genPt ξ' ⤳ centre z) (hp : genPt ξ ⤳ f (centre z)) :
    ∃ φ : regAt ξ' ⟨centre z, hq⟩ →+* ℂ, (∀ a : regAt ξ' ⟨centre z, hq⟩, ValAt ξ' z (a : Ω') (φ a)) ∧
      ∀ (r : ℕ) (b : Fin r → Li) (Γ : Matrix (Fin r) (Fin r) ℂ) (b' : Fin r → Li')
        (P : Matrix (Fin r) (Fin r) (regAt ξ' ⟨centre z, hq⟩)), M.GramAt t.PP.L (z ≫ f) b Γ →
        (∀ k, b' k = ∑ l, (P l k : Ω') • j (b l)) → M'.GramAt t'.PP.L z b' ((P.map φ)ᴴ * Γ * P.map φ) := by sorry

alias «LevelTowerAlt».«Comparison₂».«gram_up» := P2M_LevelTowerAlt_Comparison__gram_up_fc8b66609c40
