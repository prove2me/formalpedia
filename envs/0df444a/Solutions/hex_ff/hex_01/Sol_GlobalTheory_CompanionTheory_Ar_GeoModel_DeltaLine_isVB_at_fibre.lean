-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine.isVB_at_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:50:48.560332+00:00
-- url     : https://prove2.me/submissions/b7dc4795-159d-4b56-a3e5-f53a738c0032

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_3c.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFramesAwayPrime
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_ua_mul
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_ua_pow
import Theorems.hex_b0.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_ua_prod
import Theorems.hex_12.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_reg_of_mul
import Theorems.hex_f9.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_det_unit
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_deltaLat_off
import Theorems.hex_a9.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_deltaLat_fibre
import Theorems.hex_2d.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_frame_gen
import Theorems.hex_9a.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_span_const
import Theorems.hex_37.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_span_one_eq
import Theorems.hex_6a.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_exists_open_le
import Theorems.hex_fe.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_GeoModel_DeltaLine_exists_den
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chartR_le
import Theorems.hex_66.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_nbhd
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_regAt_gen
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_68.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Lat_not_inFibre_of_coprime
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_be.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_regAt_unitAt_open
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.GeoModel
open GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoModel GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine
open GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {I : Type} [Fintype I] {r : I → ℕ} {V W : I → Lat ξ Li} {p : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine
theorem _root_.solution {κ : Type} {x : κ → Ω} {Vg : I → Submodule Ω Li} (hT : CoordTie ℤ ξ x) (hp : p.Prime)
    (hV : ∀ i, (V i).IsVB (r i) (Vg i))
    (hW : ∀ i, (W i).IsVBOn {q | ∀ l : ℕ, l.Prime → l ≠ p → ¬ InFibre ξ l q} (r i) (Vg i))
    (hVW : ∀ i (q : Cpt ξ), Char0 ξ q → W i q = V i q) {q₀ : Cpt ξ} (hq₀ : InFibre ξ p q₀) :
    ∃ U : X.Opens, q₀.1 ∈ U ∧ ∃ b : Fin 1 → Ω, Submodule.span Ω (Set.range b) = ⊤ ∧
      ∀ q ∈ (Set.univ : Set (Cpt ξ)), q.1 ∈ U → (deltaLat ξ r V W p).IsFrameAt b q := by
  have hTp : ∀ q : Cpt ξ, InFibre ξ p q → ∀ l : ℕ, l.Prime → l ≠ p → ¬ InFibre ξ l q := fun q hq l hl hne =>
    Lat.not_inFibre_of_coprime q ((Nat.coprime_primes hp hl).2 hne.symm) hq
  choose U hU b hbs hb using fun i => hV i q₀ (Set.mem_univ _)
  choose U' hU' b' hbs' hb' using fun i => hW i q₀ (hTp q₀ hq₀)
  obtain ⟨U₁, hU₁, hle⟩ := exists_open_le (fun i : I ⊕ I => Sum.elim U U' i) (y := q₀.1)
    (by rintro (i | i); exacts [hU i, hU' i])
  have hbq : ∀ i (q : Cpt ξ), q.1 ∈ U₁ → (V i).IsFrameAt (b i) q :=
    fun i q hq => hb i q (Set.mem_univ _) (hle (Sum.inl i) hq)
  have hbq' : ∀ i (q : Cpt ξ), q.1 ∈ U₁ → (∀ l : ℕ, l.Prime → l ≠ p → ¬ InFibre ξ l q) →
      (W i).IsFrameAt (b' i) q := fun i q hq ht => hb' i q ht (hle (Sum.inr i) hq)
  have hex : ∀ i k, ∃ f : Fin (r i) → Ω, ∑ k', f k' • b i k' = b' i k := fun i k => by
    have h : b' i k ∈ Submodule.span Ω (Set.range (b i)) := by
      rw [hbs i, ← hbs' i]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).1 h
  choose f hf using hex
  let T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) Ω := fun i => Matrix.of fun k' k => f i k k'
  have hTm : ∀ i k, b' i k = ∑ k', T i k' k • b i k' := fun i k => (hf i k).symm
  obtain ⟨t, ht⟩ : ∃ t : Ω, t = ∏ i, (T i).det := ⟨_, rfl⟩
  have hunit : ∀ q : Cpt ξ, Char0 ξ q → q.1 ∈ U₁ → unitAt ξ q t := fun q hc hq => by
    rw [ht]
    refine ua_prod _ fun i _ => ?_
    have h1 := hbq i q hq
    have h2 := hbq' i q hq fun l hl _ => hc l hl
    exact det_unit h1 ⟨h2.1, by rw [← hVW i q hc]; exact h2.2⟩ (hTm i)
  have ht0 : t ≠ 0 := by
    let g : Cpt ξ := ⟨genPt ξ, specializes_rfl⟩
    have hg : Char0 ξ g := fun l hl hf =>
      hf ⟨Nat.cast_ne_zero.2 hl.ne_zero, regAt_gen hT.gen _, regAt_gen hT.gen _⟩
    exact (hunit g hg (q₀.2.mem_open U₁.isOpen hU₁)).1
  obtain ⟨c, hc⟩ := hT.cover q₀
  obtain ⟨s, hs, hsU⟩ := chart_nbhd hT hc.1 q₀ hc U₁ hU₁
  obtain ⟨m₁, N₁, hm₁, e₁⟩ := exists_den hT hc.1 s t
    fun q hq hch hu => (hunit q hch (hsU q hq hu)).2.1
  obtain ⟨m₂, N₂, hm₂, e₂⟩ := exists_den hT hc.1 s t⁻¹
    fun q hq hch hu => (hunit q hch (hsU q hq hu)).2.2
  obtain ⟨a, m, hnd, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.mul_pos hm₁ hm₂).ne' p hp.ne_one
  have hmu : unitAt ξ q₀ (m : Ω) :=
    not_not.1 (Lat.not_inFibre_of_coprime q₀ ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd) hq₀)
  obtain ⟨U₂, hU₂, hmU⟩ := (regAt_unitAt_open X Ω ξ q₀ (m : Ω)).2 hmu
  obtain ⟨U₃, hU₃, hsU₃⟩ := (regAt_unitAt_open X Ω ξ q₀ (s : Ω)).2 hs
  obtain ⟨C, -, hC⟩ := hT.affine c hc.1
  have hq₀C : q₀.1 ∈ C := (hC _).2 ⟨q₀.2, hc⟩
  refine ⟨C ⊓ U₂ ⊓ U₃, ⟨⟨hq₀C, hU₂⟩, hU₃⟩, fun _ => t, span_const ht0, fun q _ hq => frame_gen ht0 ?_⟩
  obtain ⟨⟨hqC, hqm⟩, hqs⟩ := hq
  obtain ⟨_, hqc⟩ := (hC q.1).1 hqC
  have hqs' := hsU₃ q hqs
  have hqU := hsU q hqc hqs'
  by_cases hqF : InFibre ξ p q
  · rw [ht]
    exact deltaLat_fibre hqF (fun i => hbq i q hqU) (fun i => hbq' i q hqU (hTp q hqF)) hTm
  · rw [deltaLat_off hqF]
    have hpu : unitAt ξ q (p : Ω) := not_not.1 hqF
    have hnu : unitAt ξ q ((m₁ * m₂ : ℕ) : Ω) := by
      rw [hn]
      push_cast
      exact ua_mul (ua_pow hpu a) (hmU q hqm)
    have r1 : t ∈ regAt ξ q := reg_of_mul (ua_mul hnu (ua_pow hqs' N₁)) (by
      have h := mul_mem (natCast_mem (regAt ξ q) m₂) (chartR_le hT hc.1 e₁ hqc)
      convert h using 1
      push_cast
      ring)
    have r2 : t⁻¹ ∈ regAt ξ q := reg_of_mul (ua_mul hnu (ua_pow hqs' N₂)) (by
      have h := mul_mem (natCast_mem (regAt ξ q) m₁) (chartR_le hT hc.1 e₂ hqc)
      convert h using 1
      push_cast
      ring)
    exact span_one_eq ⟨ht0, r1, r2⟩
end GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine
