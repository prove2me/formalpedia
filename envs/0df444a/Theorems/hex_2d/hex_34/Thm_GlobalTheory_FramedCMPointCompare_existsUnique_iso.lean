-- Prove2me | Theorems.hex_2d.hex_34.Thm_GlobalTheory_FramedCMPointCompare_existsUnique_iso
-- name    : GlobalTheory.FramedCMPointCompare.existsUnique_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:58:46.742664+00:00
-- url     : https://prove2.me/theorems/2d341d87-b83b-5488-a61f-5f63822279c0
-- title:
--   Framed CMPoint Compare: exists Unique iso
-- statement:
--   The Framed CMPoint Compare construction uses the exists Unique iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L148-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ClausesIffExistsUnique.lean#L148-L155

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_64.hex_bd.Thm_GlobalTheory_Serre_IsTensor_existsUnique_iso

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
variable {Dw : Datum H} {Xo : Moduli Dw l}

theorem GlobalTheory.FramedCMPointCompare.existsUnique_iso {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {A : Over (Sp S)}
    {ψ : A.left ⟶ Xo.univ.t.G.left} (hp : IsPullback ψ A.hom Xo.univ.t.G.hom x) :
    ∃! eY : A ≅ Over.mk (gxSnd x), eY.hom.left ≫ gxFst x = ψ := by sorry
