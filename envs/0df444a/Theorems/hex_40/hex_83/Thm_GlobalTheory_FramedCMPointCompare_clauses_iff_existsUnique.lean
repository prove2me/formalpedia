-- Prove2me | Theorems.hex_40.hex_83.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff_existsUnique
-- name    : GlobalTheory.FramedCMPointCompare.clauses_iff_existsUnique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:07:17.774517+00:00
-- url     : https://prove2.me/theorems/4083de25-a4c9-5c3b-bfb4-5d859e935aa5
-- title:
--   Framed CMPoint Compare: clauses iff exists Unique
-- statement:
--   The Framed CMPoint Compare construction uses the clauses iff exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L237-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L237-L257

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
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

theorem GlobalTheory.FramedCMPointCompare.clauses_iff_existsUnique (T : Core D) (j : ℕ) (La : ℝ) (k : (T.U j T.σ₀).Comp)
    (x₀ : ((T.U j T.σ₀).X k).dom) :
    letI := T.Q.H.starRing
    ∀ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : IndefiniteRowSideFullHecke.LatticeLetterSources.LamLetters o) (σ : o.K₁ →+* ℂ)
      (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (ψ : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
      IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o L σ y ψ ↔
        ∃! p : (o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀) × (o.xB.P.A ≅ Over.mk (gxSnd y.x)),
          (embEquiv T.σ₀ o.K₁ p.1).1 = σ ∧ p.2.hom.left ≫ gxFst y.x = ψ ∧
            LamPtClauses T j La k x₀ o ((lettersEquiv o).symm L) p.1 y p.2 := by sorry
