-- Prove2me | Theorems.hex_1d.hex_27.Thm_SheetDecomposition_liftFam
-- name    : SheetDecomposition.liftFam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:21.848241+00:00
-- url     : https://prove2.me/theorems/1d27ca47-c02a-5bf9-917a-eaa935940f2d
-- title:
--   Sheet Decomposition: lift Fam
-- statement:
--   The Sheet Decomposition construction uses the lift Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifVec.lean#L71-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifVec.lean#L71-L92

import Definitions.hex_da.hex_48.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVecA
import Definitions.hex_7d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPeriodRiemannLattice
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTangentVectorsAffineOpen
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.VerticalDeriv GlobalTheory.FibreDeriv

theorem SheetDecomposition.liftFam {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
    {t' : SAB H X'} {f : X' ⟶ X} {n g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ] (m : SABMap t' t f)
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ V) {R : (Fin n → ℂ) → RiemLat E g Λ}
    {h : (Fin n → ℂ) → (Fin g → ℂ) → Fin g → ℂ} {z : (Fin n → ℂ) → (Sp ℂ ⟶ X')} {z₀ : (Fin n → ℂ) → (Sp ℂ ⟶ X)}
    (hz : IsHolTo V z) (hf : ∀ b ∈ V, z b ≫ f = z₀ b) {e : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ t.G.left)}
    (he : IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e bz.1 bz.2))
    (G : ∀ b ∈ V, GoodExp t (z₀ b) (R b) (h b) (e b)) :
    ∃ e' : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ t'.G.left),
      IsHolTo (V ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => e' bz.1 bz.2) ∧
      ∀ b ∈ V, GoodExp t' (z b) (R b) (h b) (e' b) := by sorry
