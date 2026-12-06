-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.descends_of_points
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:15:24.095578+00:00
-- url     : https://prove2.me/submissions/727607b8-a5f0-443c-9376-3e2d39075824

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_LevQuot_invariant_descends
import Theorems.hex_ef.hex_23.Thm_GlobalTheory_LevQuot_isOpenImmersion_graph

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
variable {X Y Y' : Scheme.{0}} {M : LB X} {K : Type} [Fintype K]
theorem solution {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : Y ⟶ Sp Ω) [LocallyOfFiniteType q]
    (m : Y' ⟶ Y) [Etale m] [QuasiCompact m] [Surjective m] {I : Type} (t : I → (Y' ⟶ Y')) (ht : ∀ i, t i ≫ m = m)
    (htr : ∀ y y' : Sp Ω ⟶ Y', y ≫ m ≫ q = 𝟙 _ → y ≫ m = y' ≫ m → ∃ i, y' = y ≫ t i)
    (U : Y.Opens) (f : Γ(Y', m ⁻¹ᵁ U))
    (hf : ∀ i (e : m ⁻¹ᵁ U ≤ t i ⁻¹ᵁ (m ⁻¹ᵁ U)), ((t i).appLE _ _ e).hom f = f) :
    ∃! g : Γ(Y, U), (m.app U).hom g = f := by
  have h0 : ∀ i, 𝟙 Y' ≫ m = t i ≫ m := fun i => by rw [ht, Category.id_comp]
  let gr := fun i => pullback.lift (𝟙 Y') (t i) (h0 i)
  have hgr : ∀ i, IsOpenImmersion (gr i) := fun i => LevQuot.isOpenImmersion_graph m (t i) (h0 i)
  let π : pullback m m ⟶ Sp Ω := pullback.fst m m ≫ m ≫ q
  have : JacobsonSpace ↥(pullback m m) := LocallyOfFiniteType.jacobsonSpace π
  have hW : IsOpen (⋃ i, Set.range (gr i)) := isOpen_iUnion fun i => (gr i).isOpenEmbedding.isOpen_range
  have all : ∀ w, w ∈ ⋃ i, Set.range (gr i) := fun w => by
    by_contra hw
    obtain ⟨c, hc, hc'⟩ := nonempty_inter_closedPoints (Z := (⋃ i, Set.range (gr i))ᶜ) ⟨w, hw⟩
      hW.isClosed_compl.isLocallyClosed
    replace hc' : IsClosed {c} := hc'
    let v := pointOfClosedPoint π c hc'
    obtain ⟨i, hi⟩ := htr (v ≫ pullback.fst m m) (v ≫ pullback.snd m m)
      ((Category.assoc _ _ _).trans (pointOfClosedPoint_comp π c hc'))
      (by rw [Category.assoc, Category.assoc, pullback.condition])
    have e : (v ≫ pullback.fst m m) ≫ gr i = v := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, hi]
    refine hc (Set.mem_iUnion.2 ⟨i, (v ≫ pullback.fst m m) (IsLocalRing.closedPoint Ω), ?_⟩)
    exact (congrArg (fun a : Sp Ω ⟶ pullback m m => a (IsLocalRing.closedPoint Ω)) e).trans
      (pointOfClosedPoint_apply π c hc' _)
  obtain ⟨h₁, h₂⟩ := LevQuot.invariant_descends m t ht (fun k _ _ y y' e => by
    let w := pullback.lift y y' e
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (all (w (IsLocalRing.closedPoint k)))
    have hr : Set.range w ⊆ Set.range (gr i) := by
      rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim a (IsLocalRing.closedPoint k)]
    have e' := IsOpenImmersion.lift_fac (gr i) w hr
    have e₁ := congrArg (· ≫ pullback.fst m m) e'
    have e₂ := congrArg (· ≫ pullback.snd m m) e'
    simp only [gr, w, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at e₁ e₂
    exact ⟨i, by rw [← e₁, e₂]⟩) U
  obtain ⟨g, hg⟩ := h₂ f hf
  exact ⟨g, hg, fun g' hg' => h₁ (hg'.trans hg.symm)⟩
