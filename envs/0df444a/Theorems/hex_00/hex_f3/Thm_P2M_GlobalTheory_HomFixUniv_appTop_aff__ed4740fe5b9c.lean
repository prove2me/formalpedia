-- Prove2me | Theorems.hex_00.hex_f3.Thm_P2M_GlobalTheory_HomFixUniv_appTop_aff__ed4740fe5b9c
-- name    : P2M_GlobalTheory_HomFixUniv_appTop_aff__ed4740fe5b9c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:25.721989+00:00
-- url     : https://prove2.me/theorems/00f3cf41-cde1-5739-bde0-3d3d4158cb75
-- title:
--   P2 M Global Theory Hom Fix Univ app Top aff  ed4740fe5b9c: P2 M Global Theory Hom Fix Univ app Top aff  ed4740fe5b9c
-- statement:
--   The P2 M Global Theory Hom Fix Univ app Top aff  ed4740fe5b9c construction uses the P2 M Global Theory Hom Fix Univ app Top aff  ed4740fe5b9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearNormalisationClosedSubscheme.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearNormalisationClosedSubscheme.lean#L41-L45

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearNormalisationClosedSubscheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUniv

theorem P2M_GlobalTheory_HomFixUniv_appTop_aff__ed4740fe5b9c {Rg : Type} [CommRing Rg] {N : ℕ} (a : Γ(Sp Rg, ⊤)) :
    (affπ Rg N).appTop a = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin N) Rg))).inv
      (MvPolynomial.C ((Scheme.ΓSpecIso (CommRingCat.of Rg)).hom a)) := by sorry

alias «GlobalTheory».«HomFixUniv».«appTop_affπ» := P2M_GlobalTheory_HomFixUniv_appTop_aff__ed4740fe5b9c
