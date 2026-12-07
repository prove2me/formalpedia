-- Prove2me | Theorems.hex_2d.hex_2c.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_ltIter_succ
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.ltIter_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:05.520585+00:00
-- url     : https://prove2.me/theorems/2d2cdf40-d80d-50c1-829a-7cf378552a30
-- title:
--   QGal: lt Iter succ
-- statement:
--   The QGal construction uses the lt Iter succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L10-L12

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.QGal

theorem GlobalTheory.CompanionTheory.LTPer.QGal.ltIter_succ {A : Type} [CommRing A] (w : A) (q n : ℕ) (x : A) :
    ltIter w q (n + 1) x = w * ltIter w q n x + ltIter w q n x ^ q := by sorry
