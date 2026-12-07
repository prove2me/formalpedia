-- Prove2me | solution 1 for GlobalTheory.CompHt.sum_bLie_mem_htLat_of_pointOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:54:21.950925+00:00
-- url     : https://prove2.me/submissions/fbc62525-289a-43e6-8514-f65392350aee

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Theorems.hex_c5.hex_ef.Thm_GlobalTheory_CompHt_IndepPoint_weil_iso
import Theorems.hex_fa.hex_94.Thm_P2M_GlobalTheory_CompHt_IndepPoint_al__tateIso_c752e5e9c62e
import Theorems.hex_ec.hex_c4.Thm_GlobalTheory_CompHt_IndepPoint_exists_bLie_eq
import Theorems.hex_cb.hex_bd.Thm_GlobalTheory_CompHt_IndepPoint_map_latT_le
import Theorems.hex_29.hex_41.Thm_GlobalTheory_CompHt_IndepPoint_isEquivariant_baseChange
import Theorems.hex_bf.hex_5b.Thm_GlobalTheory_CompHt_IndepPoint_exists_corr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_CompHt_PointOver_isGrpPullback
import Theorems.hex_26.hex_1f.Thm_GlobalTheory_CompHt_pointOver_iso
import Theorems.hex_21.hex_87.Thm_GlobalTheory_Diag_isGrpPullback
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_87.hex_c3.Thm_GlobalTheory_HTLat_eigQuotLat_mono
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_HTLat_map_eigQuotLat
import Theorems.hex_3b.hex_26.Thm_GlobalTheory_HTLat_mem_eigSubLat
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_64.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_isGrpPullback
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
open GlobalTheory.KernelNoTorsion
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt
open IndepPoint
namespace GlobalTheory.CompHt
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ}
    [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
    [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C]
    [IsScalarTower ℤ_[p] O C] [Algebra c.F C] [StarRing (𝓞 E)] {T : CDVR} {x₀ : Sp T.Fr ⟶ Xo.X} {k : T.Fr →+* C}
    {kO kO' : T.V →+* O} {P P' : Point p v O (𝓞 E)} {ψ : P.A.A.left ⟶ Xo.univ.t.G.left}
    {ψ' : P'.A.A.left ⟶ Xo.univ.t.G.left} (h : PointOver P x₀ k kO ψ) (h' : PointOver P' x₀ k kO' ψ')
    (τ : E →+* ℂ) {n : ℕ} {u : Fin n → (Sp (DualNumber C) ⟶ Xo.univ.t.G.left)} {x : Fin n → LieG P.Gt}
    {x' : Fin n → LieG P'.Gt} (hx : ∀ j, LieTie P ψ (x j) (u j)) (hx' : ∀ j, LieTie P' ψ' (x' j) (u j))
    (a : Fin n → C) (ha : ∑ j, a j • P.bLie (x j) ∈ htLat c P τ) : ∑ j, a j • P'.bLie (x' j) ∈ htLat c P' τ := by
  classical
  obtain ⟨α, g, hα, hg, h1, h2, h3, h4⟩ := GlobalTheory.CompHt.pointOver_iso E H Dw l Xo p C v O T x₀ k kO kO' P P' ψ ψ' h h'
  let e : P.T ≃ₗ[ℤ_[p]] P'.T := tateIso p α
  obtain ⟨r, hr⟩ := exists_bLie_eq e fun s t => Tate.ext fun m =>
    weil_iso α h4 (one_le_ppow p m) (s.lev_pow m) (t.lev_pow m)
  have hb : ∀ j, P'.bLie (x' j) = r • e.toLinearMap.baseChange C (P.bLie (x j)) := fun j => hr _ _ fun t => by
    obtain ⟨y, hy, hy'⟩ := exists_corr h'.isGrpPullback.1 α.hom h1 g h2 (hx j) (hx' j)
    exact al₀_tateIso α h4 g hg h2 hy hy' t
  have he := isEquivariant_baseChange e fun b t => Tate.ext fun m => by
    change (t.lev m ≫ P.oA.act b) ≫ α.hom = (t.lev m ≫ α.hom) ≫ P'.oA.act b
    rw [Category.assoc, Category.assoc, h3]
  have hs : ∑ j, a j • P'.bLie (x' j) =
      algebraMap ℤ_[p] O r • e.toLinearMap.baseChange C (∑ j, a j • P.bLie (x j)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb, map_smul, smul_comm, ← algebraMap_smul C (algebraMap ℤ_[p] O r), ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]
  rw [hs]
  refine Submodule.smul_mem _ _ ?_
  unfold htLat at ha ⊢
  split_ifs at ha ⊢
  · refine eigQuotLat_mono _ _ _ (map_latT_le e) ?_
    rw [← map_eigQuotLat _ _ he]
    exact Submodule.mem_map_of_mem ha
  · obtain ⟨ha1, ha2⟩ := (mem_eigSubLat _).1 ha
    refine (mem_eigSubLat _).2 ⟨map_latT_le e (Submodule.mem_map_of_mem ha1), mem_eigenSub.2 fun b => ?_⟩
    rw [← he, mem_eigenSub.1 ha2 b, map_smul]
end GlobalTheory.CompHt
