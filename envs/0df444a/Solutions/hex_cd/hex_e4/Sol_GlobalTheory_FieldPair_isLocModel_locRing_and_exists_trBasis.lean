-- Prove2me | solution 1 for GlobalTheory.FieldPair.isLocModel_locRing_and_exists_trBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:09:08.719403+00:00
-- url     : https://prove2.me/submissions/57def33e-3ee5-4c75-86d9-e1681dbd6218

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_20.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrict
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Theorems.hex_9a.hex_6e.Thm_GlobalTheory_FieldPair_preimage_fromSpecStalk_eq_constFn
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_FieldPair_Dominates_trans
import Theorems.hex_95.hex_2b.Thm_GlobalTheory_FieldPair_isLocModel_locRing
import Theorems.hex_35.hex_3c.Thm_GlobalTheory_OpenDim_ringKrullDim_affineOpen
import Theorems.hex_9a.hex_ad.Thm_GlobalTheory_OpenDim_topologicalKrullDim_open
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
namespace GlobalTheory.FieldPair
theorem _root_.solution {k : Type} [Field k] (X : Scheme.{0}) [IsIntegral X]
    (p : X ⟶ Sp k) [LocallyOfFiniteType p] (n : ℕ) (x : X) (hn : topologicalKrullDim X = n) :
    IsLocModel (Cartier.constFn p) (locRing x) ∧
      ∃ z : Fin n → X.functionField, TrBasis (Cartier.constFn p) z := by
  refine ⟨isLocModel_locRing x, ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have hne : (U : Set X).Nonempty := ⟨x, hxU⟩
  obtain ⟨d, h₁, h₂⟩ := GlobalTheory.OpenDim.ringKrullDim_affineOpen k p hU hne
  have e₁ := GlobalTheory.OpenDim.topologicalKrullDim_open k p U hne
  have e₂ : topologicalKrullDim (U : Set X) = ringKrullDim Γ(X, U) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact topologicalKrullDim_eq_of_isEmbedding hU.fromSpec.isOpenEmbedding.isEmbedding
      hU.range_fromSpec
  have hdn : d = n := by
    have : ((d : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by rw [← h₁, ← e₂, e₁, hn]
    exact_mod_cast this
  subst hdn
  rw [preimage_fromSpecStalk_eq_constFn] at h₂
  letI := (Cartier.constFn p).toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k X.functionField
  have hc : Cardinal.mk s = (d : Cardinal) := hs.cardinalMk_eq_trdeg.trans h₂
  have hfin : Fintype s := (Cardinal.lt_aleph0_iff_fintype.mp (hc ▸ Cardinal.nat_lt_aleph0 d)).some
  have hcard : Fintype.card s = d := by
    have := hc; rw [Cardinal.mk_fintype] at this; exact_mod_cast this
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i : X.functionField), ?_⟩
  unfold TrBasis
  exact hs.comp_equiv e
end GlobalTheory.FieldPair
