-- Prove2me | solution 1 for PositivityTheory.HtPt.Rg.torsFun_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:06:27.859382+00:00
-- url     : https://prove2.me/submissions/428f70a7-0733-4d35-9ff5-613c81787e04

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_d4.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgProd
import Theorems.hex_1e.hex_e9.Thm_PositivityTheory_HtPt_Rg_exists_ev
import Theorems.hex_60.hex_a5.Thm_PositivityTheory_HtPt_Rg_mem_torsFun_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rg
open scoped TensorProduct
variable {R : Type} [CommRing R] {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [GrpObj G']
variable {p : ℕ}
namespace PositivityTheory.HtPt.Rg
theorem _root_.solution (C : Type) [Field C] [Algebra R C] (T : TorsRep G p) (T' : TorsRep G' p)
    {N N' : Type} [AddCommGroup N] [AddCommGroup N']
    {pt : N → (sp (R₀ := R) R ⟶ G)} {pt' : N' → (sp (R₀ := R) R ⟶ G')}
    (h : IsTorsPts G p pt) (h' : IsTorsPts G' p pt') :
    torsFun C (prodRep T T') (fun z : N × N' => lift (pt z.1) (pt' z.2)) =
      tens (torsFun C T pt) (torsFun C T' pt') := by
  obtain ⟨e, he, ue⟩ := exists_ev T h
  obtain ⟨e', he', ue'⟩ := exists_ev T' h'
  let E : N × N' → (T.A ⊗[R] T'.A →ₐ[R] R) := fun z =>
    Algebra.TensorProduct.lift (e z.1) (e' z.2) (fun _ _ => Commute.all _ _)
  have hE : ∀ z, spMap (E z) ≫ (prodRep T T').y = lift (pt z.1) (pt' z.2) := by
    intro z
    show spMap (E z) ≫ prodPt T T' = _
    rw [prodPt_iff]
    refine ⟨?_, ?_⟩
    · simp only [E]
      rw [Algebra.TensorProduct.lift_comp_includeLeft, he, lift_fst]
    · simp only [E]
      rw [lift_right, he', lift_snd]
  have uE : ∀ z (φ : T.A ⊗[R] T'.A →ₐ[R] R), spMap φ ≫ (prodRep T T').y = lift (pt z.1) (pt' z.2) →
      φ = E z := by
    intro z φ hφ
    obtain ⟨h1, h2⟩ := (prodPt_iff T T' φ _).1 hφ
    rw [lift_fst] at h1
    rw [lift_snd] at h2
    apply Algebra.TensorProduct.ext
    · simp only [E]
      rw [Algebra.TensorProduct.lift_comp_includeLeft]
      exact ue _ _ h1
    · exact (ue' _ _ h2).trans (lift_right (e z.1) (e' z.2) (fun _ _ => Commute.all _ _)).symm
  have hS := mem_torsFun_iff (C := C) T he ue
  have hS' := mem_torsFun_iff (C := C) T' he' ue'
  have hP := mem_torsFun_iff (C := C) (prodRep T T') hE uE
  have hten : ∀ (z : N × N') (a : T.A) (b : T'.A),
      algebraMap R C (E z (a ⊗ₜ[R] b)) = algebraMap R C (e z.1 a) * algebraMap R C (e' z.2 b) := by
    intro z a b
    simp [E]
  have aux : ∀ t : T.A ⊗[R] T'.A,
      (fun z : N × N' => algebraMap R C (E z t)) ∈ tens (torsFun C T pt) (torsFun C T' pt') := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      have h0 : (fun z : N × N' => algebraMap R C (E z 0)) = 0 := by
        funext z
        simp
      rw [h0]
      exact zero_mem _
    | tmul a b =>
      apply Submodule.subset_span
      refine ⟨fun x => algebraMap R C (e x a), (hS _).2 ⟨a, rfl⟩,
        fun x => algebraMap R C (e' x b), (hS' _).2 ⟨b, rfl⟩, ?_⟩
      funext z
      exact hten z a b
    | add s t hs ht =>
      have h2 : (fun z : N × N' => algebraMap R C (E z (s + t))) =
          (fun z => algebraMap R C (E z s)) + (fun z => algebraMap R C (E z t)) := by
        funext z
        simp
      rw [h2]
      exact add_mem hs ht
  apply le_antisymm
  · intro f hf
    obtain ⟨t, rfl⟩ := (hP f).1 hf
    exact aux t
  · unfold tens
    rw [Submodule.span_le]
    rintro F ⟨g, hg, k, hk, rfl⟩
    obtain ⟨a, rfl⟩ := (hS g).1 hg
    obtain ⟨b, rfl⟩ := (hS' k).1 hk
    exact (hP _).2 ⟨(a ⊗ₜ[R] b : T.A ⊗[R] T'.A), funext fun z => (hten z a b).symm⟩
end PositivityTheory.HtPt.Rg
