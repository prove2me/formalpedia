-- Prove2me | Theorems.hex_0d.hex_5e.Thm_Formalism_L2_Pj_FrCov_Rl_bor
-- name    : Formalism.L2.Pj.FrCov.Rl.bor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:14:02.306143+00:00
-- url     : https://prove2.me/theorems/0d5ecf4a-c74d-5eb3-84b0-451a64c56018
-- title:
--   Rl: bor
-- statement:
--   The Rl construction uses the bor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrCovA.lean#L169-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrCovA.lean#L169-L200

import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FrCov
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
variable (hS' : Out.SecBaseChangeAnySt) (hT : Out.SecTwistSt) {R T T' : Type} [CommRing R] [Algebra c.F R] [CommRing T]
  [Algebra c.F T] [CommRing T'] [Algebra c.F T']
variable {y : FrPt Xo c R} {a : R →ₐ[c.F] T} {M M' N : Mx Dw T} {t t' r : T} {z z' : FrPt Xo c T} {w : FrPt Xo c T'}

theorem Formalism.L2.Pj.FrCov.Rl.bor (h : Rl y a M t z) (hx : z'.x = z.x) :
    ((∀ τ i, IsCombAt z.x (z.u τ) (N τ i) (z'.u τ i)) ∧ ∃ pm : Gx z'.x ⟶ Gx z.x,
      pm ≫ (snd (Over.mk z.x) Xo.univ.t.G).left = (snd (Over.mk z'.x) Xo.univ.t.G).left ∧
      pm ≫ (fst (Over.mk z.x) Xo.univ.t.G).left = (fst (Over.mk z'.x) Xo.univ.t.G).left ∧
      ∀ (i : Fin 1 → Xo.univ.t.PP.L.ι) (h : (PPx z'.x).U i ≤ pm ⁻¹ᵁ (PPx z.x).U i),
        (pm.appLE _ _ h).hom (scal z.x r i * z.s.f i) = z'.s.f i) ↔ Rl y a (fun τ => N τ * M τ) (r * t) z' := by sorry
