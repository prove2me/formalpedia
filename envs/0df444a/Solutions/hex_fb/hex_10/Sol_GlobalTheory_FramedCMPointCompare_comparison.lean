-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:54.689574+00:00
-- url     : https://prove2.me/submissions/89e078c4-9f8b-41ac-a8a6-b2f515f22971

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_98.hex_fd.Thm_GlobalTheory_FramedCMPointCompare_isLetter_iff
import Theorems.hex_bd.hex_95.Thm_GlobalTheory_FramedCMPointCompare_isGood_iff
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff
import Theorems.hex_40.hex_83.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff_existsUnique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_FramedCMPointCompare_lattice_iff
import Theorems.hex_d0.hex_62.Thm_GlobalTheory_FramedCMPointCompare_lamPtSt_iff
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable {D : D7}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution :
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] (H : Host E) (l : Level H) (c : Coeff l)
      (nΨ n' : ℕ) (o : LamObj c nΨ n') (L : LamLetters o),
      (∀ k w, L.IsLetter k w ↔ (lettersEquiv o L).IsLetter k w) ∧ (L.IsGood ↔ (lettersEquiv o L).IsGood)) ∧
    (∀ (D : D7) (T : Core D) (j : ℕ) (La : ℝ) (k : (T.U j T.σ₀).Comp) (x₀ : ((T.U j T.σ₀).X k).dom),
      letI := T.Q.H.starRing
      (∀ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : LamLetters o) (σ₁ : o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀)
        (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (eY : o.xB.P.A ≅ Over.mk (gxSnd y.x)),
        LamPtClauses T j La k x₀ o L σ₁ y eY ↔
          IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o (lettersEquiv o L) (embEquiv T.σ₀ o.K₁ σ₁).1 y
            (eY.hom.left ≫ gxFst y.x)) ∧
      ∀ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : IndefiniteRowSideFullHecke.LatticeLetterSources.LamLetters o) (σ : o.K₁ →+* ℂ)
        (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (ψ : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
        IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o L σ y ψ ↔
          ∃! p : (o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀) × (o.xB.P.A ≅ Over.mk (gxSnd y.x)),
            (embEquiv T.σ₀ o.K₁ p.1).1 = σ ∧ p.2.hom.left ≫ gxFst y.x = ψ ∧
              LamPtClauses T j La k x₀ o ((lettersEquiv o).symm L) p.1 y p.2) ∧
    (∀ (D : D7) (T : Core D), LawsCore T → ∀ j, InR D j → ∀ (k : (T.U j T.σ₀).Comp) (Xx : DataX D.host.E D.R.r),
      Xx.toData = (T.U j T.σ₀).X k → ((∀ a ∈ D.host.AA, ∀ v ∈ Xx.L', a • v ∈ Xx.Λ) ↔
        Xx.Λ = Submodule.span (𝓞 D.host.E) {v | ∃ a ∈ D.host.AA, ∃ u ∈ Xx.L', v = a • u})) ∧
    ∀ (D : D7) (T : Core D) (j : ℕ), (∀ La, LamPtSt T j La) ↔ IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtSt T j :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ L => ⟨isLetter_iff L, isGood_iff L⟩,
    fun _ T j La k x₀ => ⟨clauses_iff T j La k x₀, clauses_iff_existsUnique T j La k x₀⟩,
    fun _ _ h _ hj k Xx hX => lattice_iff h hj k Xx hX, fun _ => lamPtSt_iff⟩
end GlobalTheory.FramedCMPointCompare
