-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:12:57.453225+00:00
-- url     : https://prove2.me/submissions/966f3780-dc16-4ec8-87f6-9782a45c4b6d

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_8b.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_opRing_stable
import Theorems.hex_b0.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_eigen_op
import Theorems.hex_3b.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_sandwich
import Theorems.hex_ab.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_charZero_of_hodgeCpt
import Theorems.hex_18.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_emb_mem
import Theorems.hex_66.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_lat_act
import Theorems.hex_c7.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_V_eq
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_mem_regAt_gen
import Theorems.hex_0b.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_connectedSpace_X
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_T_lie_lattice_vector_bundle_of_smooth
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐}
variable (𝔐)
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution (Fl : 𝔐.Flag) (s : CMType H ⊕ CMType H) (x : 𝔐.X) :
    ∃ W : 𝔐.X.Opens, x ∈ W ∧ ∃ m : ℕ, 0 < m ∧ ∀ p : Cpt 𝔐.ξ, p.1 ∈ W → Good 𝔐 Fl m s p := by
  have hgen : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  haveI := charZero_of_hodgeCpt 𝔐
  haveI := 𝔐.t.semi.smooth
  haveI := 𝔐.t.semi.geomConnected
  haveI := connectedSpace_X 𝔐
  haveI : ConnectedSpace 𝔐.t.G.left := GeometricallyConnected.connectedSpace 𝔐.t.G.hom 𝔐.t.G.hom.isOpenMap
  obtain ⟨g, hdim⟩ := exists_dim_of_preconnected 𝔐.t.G.hom (Classical.arbitrary _)
  have hVB := (GlobalTheory.T.lie_lattice_vector_bundle_of_smooth 𝔐.X 𝔐.t.G g Ω 𝔐.ξ 𝔐.Li 𝔐.M hgen hdim).1
  let p₀ : Cpt 𝔐.ξ := ⟨x, 𝔐.all x⟩
  obtain ⟨U₁, hx₁, b, hbs, hbf⟩ := Fl.sub s p₀ (Set.mem_univ _)
  obtain ⟨U₂, hx₂, c', hcs, hcf⟩ := hVB p₀ (Set.mem_univ _)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ := 𝔐.X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((U₁ ⊓ U₂ : 𝔐.X.Opens) : Set 𝔐.X) from ⟨hx₁, hx₂⟩) (U₁ ⊓ U₂).isOpen
  replace hW : IsAffineOpen W := hW
  have hgW : genPt 𝔐.ξ ∈ W := (𝔐.all x).mem_open W.isOpen hxW
  obtain ⟨Dn, hDpos, T, hT, hTe, hTD⟩ := exists_eigen_op 𝔐.ρ (𝔐.emb s)
  have hN : ((∏ p ∈ S, p : ℕ) : Ω) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p hp => (𝔐.S_prime p hp).ne_zero)
  have hb' : ∀ q : Cpt 𝔐.ξ, q.1 ∈ W → (𝔐.V s).IsFrameAt b q := fun q hq => hbf q (Set.mem_univ _) (hle hq).1
  have hc' : ∀ q : Cpt 𝔐.ξ, q.1 ∈ W → 𝔐.M.lat.IsFrameAt c' q := fun q hq => hcf q (Set.mem_univ _) (hle hq).2
  let qg : Cpt 𝔐.ξ := ⟨genPt 𝔐.ξ, specializes_rfl⟩
  have hug : unitAt 𝔐.ξ qg ((∏ p ∈ S, p : ℕ) : Ω) := ⟨hN, mem_regAt_gen 𝔐 hgen _, mem_regAt_gen 𝔐 hgen _⟩
  have hbe : ∀ j, b j ∈ eigSp 𝔐.ρ (𝔐.emb s) := fun j => by
    have h1 : b j ∈ 𝔐.V s qg := by
      rw [(hb' qg hgW).2]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [V_eq 𝔐 s qg hug] at h1
    exact h1.2
  have hst : ∀ q : Cpt 𝔐.ξ, ∀ e ∈ 𝔐.M.lat q, T e ∈ 𝔐.M.lat q := fun q =>
    opRing_stable (𝔐.M.lat q).toAddSubgroup (fun a e he => lat_act 𝔐 q a e he)
      (fun a e he => (𝔐.M.lat q).smul_mem ⟨_, emb_mem 𝔐 s q a⟩ he) hT
  obtain ⟨m, π, hm, hδ, hq⟩ := exists_sandwich 𝔐.M.lat (𝔐.V s) W hW (fun z _ => 𝔐.all z) hgW (∏ p ∈ S, p) hN b c'
    (hb' p₀ hxW).1 (hc' p₀ hxW).1 hcs (fun q hq => (hb' q hq).2) (fun q hq => (hc' q hq).2) T Dn
    (Nat.cast_ne_zero.2 hDpos.ne') (fun j => hTD _ (hbe j))
    (fun q _ hu e he => by
      rw [V_eq 𝔐 s q hu] at he
      exact he.1)
    (fun q _ hu e he => by
      rw [V_eq 𝔐 s q hu]
      exact ⟨hst q e he, hTe e⟩)
  exact ⟨W, hxW, m, hm, fun p hp => ⟨b, π, hbs, hb' p hp, (hq p hp).1, hδ, (hq p hp).2⟩⟩
end GlobalTheory.CompanionTheory.Ar.Sandwich
