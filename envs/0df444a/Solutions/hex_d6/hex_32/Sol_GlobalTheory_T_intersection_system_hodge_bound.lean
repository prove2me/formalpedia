-- Prove2me | solution 1 for GlobalTheory.T.intersection_system_hodge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:51.402222+00:00
-- url     : https://prove2.me/submissions/7e154eb4-7bc0-43ec-8696-35267ec4d944

import Mathlib
import Definitions.hex_23.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeBound
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_84.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeThirdStatement
import Definitions.hex_61.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeFourthStatement
import Definitions.hex_49.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockMatrixGramNormalStatement
import Definitions.hex_34.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFramesStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_ba.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeBoundStatement
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_0e.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_blk_hh
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_blk_ht
import Theorems.hex_78.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_blk_th
import Theorems.hex_3e.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_blk_tt
import Theorems.hex_50.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_blockEquiv_inl
import Theorems.hex_5e.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_blockEquiv_inr
import Theorems.hex_c7.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_exists_coeff
import Theorems.hex_3a.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_mem_Vgen_of_mem_V
import Theorems.hex_54.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_replaceTail_eq
import Theorems.hex_eb.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_replaceTail_head
import Theorems.hex_25.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_replaceTail_linearIndependent
import Theorems.hex_bc.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_replaceTail_tail
import Theorems.hex_c2.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_span_replaceTail
import Theorems.hex_95.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_SmallGram_tailIdx_injective
import Theorems.hex_3d.hex_88.Thm_GlobalTheory_T_block_matrix_gram_normal
import Theorems.hex_5c.hex_e7.Thm_GlobalTheory_T_component_data_hodge_fourth
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_T_component_data_hodge_third
import Theorems.hex_bd.hex_a0.Thm_GlobalTheory_T_gram_matrix_two_frames
import Theorems.hex_2e.hex_30.Thm_GlobalTheory_T_interior_point_polarised
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Main
end Main
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.SmallGram
theorem quotNormSq_eq_det : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X) (τ : CMType H) (b : Fin Dc.N → W τ) (s : Fin (Dc.N - Dc.j) → Or.𝔐.Li) (h : genPt Or.𝔐.ξ ⤳ centre z) (G : Matrix (Fin Dc.N) (Fin Dc.N) ℂ), Or.𝔐.Interior z → (Lat.comap (fun p => Or.𝔐.V (Or.bg τ) p ⊔ Or.𝔐.V (Or.sm τ) p) (Or.i τ)).IsFrameAt b ⟨centre z, h⟩ → Submodule.span Ω (Set.range (b ∘ headIdx Dc.j_le_N)) = Hd.F τ → (∀ k, s k ∈ Or.𝔐.Vgen (Or.sm τ)) → (∀ k, Or.i τ (b (tailIdx Dc.j_le_N k)) - s k ∈ Or.𝔐.V (Or.bg τ) ⟨centre z, h⟩) → (Or.𝔐.V (Or.sm τ)).IsFrameAt s ⟨centre z, h⟩ → Or.𝔐.M.GramAt Or.𝔐.t.PP.L z (fun k => Or.i τ (b k)) G → G.PosDef → ∃ Γ : Matrix (Fin (Dc.N - Dc.j)) (Fin (Dc.N - Dc.j)) ℂ, Or.𝔐.M.GramAt Or.𝔐.t.PP.L z s Γ ∧ Γ.PosDef ∧ quotNormSq Dc.j_le_N G = Γ.det.re := by
  intro E _ _ _ H D l Xo c Y II K _ J _ Ω _ _ W _ _ Dc Hd S₀ Or z τ b s h G hI hb hF hs hd hsf hG hGp
  classical
  haveI : CharZero Ω := algebraRat.charZero Ω
  have hj := Dc.j_le_N
  have hr : ∀ k, ∃ x, Or.i τ x = s k := fun k => by
    have : s k ∈ LinearMap.range (Or.i τ) := by
      rw [Or.i_range]; exact Submodule.mem_sup_right (hs k)
    exact this
  choose x hx using hr
  have h1 : ∀ k, b (tailIdx hj k) - x k ∈ Submodule.span (regAt Or.𝔐.ξ ⟨centre z, h⟩) (Set.range b) := by
    intro k
    rw [← hb.2]
    show Or.i τ (b (tailIdx hj k) - x k) ∈ Or.𝔐.V (Or.bg τ) ⟨centre z, h⟩ ⊔ Or.𝔐.V (Or.sm τ) ⟨centre z, h⟩
    rw [map_sub, hx]
    exact Submodule.mem_sup_left (hd k)
  have h2 : ∀ k, b (tailIdx hj k) - x k ∈ Submodule.span Ω (Set.range (b ∘ headIdx hj)) := by
    intro k
    rw [hF, Or.F_eq, Submodule.mem_comap, map_sub, hx]
    exact mem_Vgen_of_mem_V Or.𝔐 (Or.bg τ) ⟨centre z, h⟩ (hd k)
  obtain ⟨C, hCA, hC⟩ := exists_coeff hj _ hb.1 h1 h2
  have hval : ∀ a k, ∃ r : ℂ, ValAt Or.𝔐.ξ z (C a k) r := by
    intro a k
    obtain ⟨st, hst⟩ := hCA a k
    exact ⟨_, h, st, hst, rfl⟩
  choose Cz hCz using hval
  have hT : ∀ p q, ValAt Or.𝔐.ξ z (blk hj C p q) (blk hj (Matrix.of Cz) p q) := by
    have v0 : ValAt Or.𝔐.ξ z (0 : Ω) (0 : ℂ) := ⟨h, 0, map_zero _, map_zero _⟩
    have v1 : ValAt Or.𝔐.ξ z (1 : Ω) (1 : ℂ) := CxVal.one h
    intro p q
    obtain ⟨u, rfl⟩ := (blockEquiv hj).surjective p
    obtain ⟨u', rfl⟩ := (blockEquiv hj).surjective q
    rcases u with a | k <;> rcases u' with a' | k'
    · simp only [blockEquiv_inl, blk_hh]; split_ifs <;> assumption
    · simp only [blockEquiv_inl, blockEquiv_inr, blk_ht]; exact hCz a k'
    · simp only [blockEquiv_inl, blockEquiv_inr, blk_th]; exact v0
    · simp only [blockEquiv_inr, blk_tt]; split_ifs <;> assumption
  set b' := replaceTail hj b x with hb'
  have hframe : (Lat.comap (fun p => Or.𝔐.V (Or.bg τ) p ⊔ Or.𝔐.V (Or.sm τ) p) (Or.i τ)).IsFrameAt b'
      ⟨centre z, h⟩ :=
    ⟨replaceTail_linearIndependent hj hb.1 hC, by rw [hb.2, hb', span_replaceTail hj _ hCA hC]⟩
  obtain ⟨G', hG', hG'p⟩ := GlobalTheory.T.component_data_hodge_third E H D l Xo c Y II K J Ω W Dc Hd S₀ Or z τ b' h hI hframe
  have hpol := GlobalTheory.T.interior_point_polarised E H D l Xo c Y S₀ Ω K J Dc.y Or.𝔐 z hI
  have hchange : G' = (blk hj (Matrix.of Cz)).conjTranspose * G * blk hj (Matrix.of Cz) :=
    GlobalTheory.T.gram_matrix_two_frames E H D l Xo c Y S₀ Ω K J Dc.y Or.𝔐 z Dc.N (fun k => Or.i τ (b k)) (fun k => Or.i τ (b' k)) G G'
      (blk hj C) (blk hj (Matrix.of Cz)) hpol hG hG'
      (fun q => by rw [hb', replaceTail_eq hj hC, map_sum]; simp only [map_smul]) hT
  obtain ⟨v, hv, hip⟩ := id hG'
  have hhead : ∀ a, Or.i τ (b' (headIdx hj a)) ∈ Or.𝔐.Vgen (Or.bg τ) := by
    intro a
    rw [hb', replaceTail_head]
    have : b (headIdx hj a) ∈ Hd.F τ := by
      rw [← hF]; exact Submodule.subset_span ⟨a, rfl⟩
    rw [Or.F_eq] at this
    exact this
  have htail : ∀ k, Or.i τ (b' (tailIdx hj k)) = s k := fun k => by
    rw [hb', replaceTail_tail, hx]
  have horth : ∀ a k, G' (headIdx hj a) (tailIdx hj k) = 0 := fun a k =>
    GlobalTheory.T.component_data_hodge_fourth E H D l Xo c Y II K J Ω W Dc Hd S₀ Or z τ _ _ _ _ _ hI (hhead a)
      (by show Or.i τ (b' (tailIdx hj k)) ∈ _; rw [htail]; exact hs k) (hv _) (hv _) (hip _ _)
  refine ⟨G'.submatrix (tailIdx hj) (tailIdx hj),
    ⟨fun k => v (tailIdx hj k), fun k => ?_, fun p q => hip _ _⟩, hG'p.submatrix (tailIdx_injective hj), ?_⟩
  · rw [← htail]; exact hv _
  · exact GlobalTheory.T.block_matrix_gram_normal Dc.N Dc.j hj G G' _ _ hGp hchange (blk_hh hj _) (fun k a => blk_th hj _ a k) (blk_tt hj _)
      horth (fun _ _ => rfl)
end GlobalTheory.CompanionTheory.Ar.SmallGram
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (z : Spec (CommRingCat.of ℂ) ⟶ Or.𝔐.X) (τ : CMType H) (b : Fin Dc.N → W τ) (s : Fin (Dc.N - Dc.j) → Or.𝔐.Li) (h : genPt Or.𝔐.ξ ⤳ centre z) (G : Matrix (Fin Dc.N) (Fin Dc.N) ℂ), Or.𝔐.Interior z → (Lat.comap (fun p => Or.𝔐.V (Or.bg τ) p ⊔ Or.𝔐.V (Or.sm τ) p) (Or.i τ)).IsFrameAt b ⟨centre z, h⟩ → Submodule.span Ω (Set.range (b ∘ headIdx Dc.j_le_N)) = Hd.F τ → (∀ k, s k ∈ Or.𝔐.Vgen (Or.sm τ)) → (∀ k, Or.i τ (b (tailIdx Dc.j_le_N k)) - s k ∈ Or.𝔐.V (Or.bg τ) ⟨centre z, h⟩) → (Or.𝔐.V (Or.sm τ)).IsFrameAt s ⟨centre z, h⟩ → Or.𝔐.M.GramAt Or.𝔐.t.PP.L z (fun k => Or.i τ (b k)) G → G.PosDef → ∃ Γ : Matrix (Fin (Dc.N - Dc.j)) (Fin (Dc.N - Dc.j)) ℂ, Or.𝔐.M.GramAt Or.𝔐.t.PP.L z s Γ ∧ Γ.PosDef ∧ quotNormSq Dc.j_le_N G = Γ.det.re := by
  first | exact @GlobalTheory.CompanionTheory.Ar.SmallGram.quotNormSq_eq_det | exact GlobalTheory.CompanionTheory.Ar.SmallGram.quotNormSq_eq_det | (intros; apply GlobalTheory.CompanionTheory.Ar.SmallGram.quotNormSq_eq_det <;> assumption)
