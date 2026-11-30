-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp.jet_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:21.772478+00:00
-- url     : https://prove2.me/submissions/f56239e5-21f2-45e7-b10d-36e795585a1b

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_08.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionRatioOverlap
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_jet_cmp_ring
import Theorems.hex_d5.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_iter_der_res
import Theorems.hex_25.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_JetCmp_res_res
import Theorems.hex_ce.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_der_const_mul
import Theorems.hex_87.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_der_mul
import Theorems.hex_f7.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_const
import Theorems.hex_b5.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_InvDer_ev_res
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_17.hex_65.Thm_GroundTheory_Arith_SchemeCoh_ev_res
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp
namespace GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [Field K] (G : Over (Sp R)) [GrpObj G] (v₀ : epsAt (𝟙 (Sp R)) ⟶ G) (hv₀ : IsTanAt G (𝟙 (Sp R)) v₀) (y : Sp K ⟶ G.left) (V₀ V₁ : G.left.Opens) (h₀ : IsAffineOpen V₀) (h₁ : IsAffineOpen V₁) (t₀ : ⊤ ≤ y ⁻¹ᵁ V₀) (t₁ : ⊤ ≤ y ⁻¹ᵁ V₁) (t : ⊤ ≤ y ⁻¹ᵁ (V₀ ⊓ V₁)) (r : ℕ) (f : Fin r → Γ(G.left, V₀)) (f' : Fin r → Γ(G.left, V₁)) (uu : Γ(G.left, V₀ ⊓ V₁)), ev y _ t uu ≠ 0 → (∀ j, (G.left.presheaf.map (homOfLE (inf_le_left : V₀ ⊓ V₁ ≤ V₀)).op).hom (f j) = uu * (G.left.presheaf.map (homOfLE (inf_le_right : V₀ ⊓ V₁ ≤ V₁)).op).hom (f' j)) → ∀ (i : ℕ) (c : Fin r → R), (∀ k < i, ∑ j, bmap (y ≫ G.hom) (c j) * ev y V₀ t₀ ((der v₀ hv₀ h₀)^[k] (f j)) = 0) → ∑ j, bmap (y ≫ G.hom) (c j) * ev y V₀ t₀ ((der v₀ hv₀ h₀)^[i] (f j)) = ev y _ t uu * ∑ j, bmap (y ≫ G.hom) (c j) * ev y V₁ t₁ ((der v₀ hv₀ h₁)^[i] (f' j)) := by
  intro R K _ _ G _ v₀ hv₀ y V₀ V₁ h₀ h₁ t₀ t₁ t r f f' uu hu hf i c hyp
  obtain ⟨W, hWa, hWy, hWle'⟩ := exists_isAffineOpen_mem_and_subset
    (X := G.left) (x := y (default : PrimeSpectrum K)) (U := V₀ ⊓ V₁) (t (show _ ∈ (⊤ : (Sp K).Opens) from trivial))
  have hWle : W ≤ V₀ ⊓ V₁ := hWle'
  have tW : ⊤ ≤ y ⁻¹ᵁ W := by
    intro p _
    rw [Subsingleton.elim p (default : PrimeSpectrum K)]
    exact hWy
  have l0 : W ≤ V₀ := hWle.trans inf_le_left
  have l1 : W ≤ V₁ := hWle.trans inf_le_right
  have key := jet_cmp_ring (der v₀ hv₀ hWa) (der_mul v₀ hv₀ hWa) (ev y W tW) r
    (fun j => constFn G.hom W (c j))
    (fun j => (G.left.presheaf.map (homOfLE l0).op).hom (f j))
    (fun j => (G.left.presheaf.map (homOfLE l1).op).hom (f' j))
    ((G.left.presheaf.map (homOfLE hWle).op).hom uu)
    (fun j g => der_const_mul v₀ hv₀ hWa (c j) g)
    (by rw [ev_res y hWle t tW]; exact hu)
    (fun j => by
      have := congrArg (G.left.presheaf.map (homOfLE hWle).op).hom (hf j)
      rw [map_mul, res_res _ _ l0, res_res _ _ l1] at this
      exact this)
    i
    (fun k hk => by
      have := hyp k hk
      simp only [iter_der_res v₀ hv₀ h₀ hWa l0, ev_res y l0 t₀ tW, ev_const]
      exact this)
  simp only [iter_der_res v₀ hv₀ h₀ hWa l0, iter_der_res v₀ hv₀ h₁ hWa l1, ev_res y l0 t₀ tW, ev_res y l1 t₁ tW,
    ev_res y hWle t tW, ev_const] at key
  exact key
end GlobalTheory.CompanionTheory.Ar.InvDer.JetCmp
