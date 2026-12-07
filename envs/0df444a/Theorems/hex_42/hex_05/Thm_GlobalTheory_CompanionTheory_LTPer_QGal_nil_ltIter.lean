-- Prove2me | Theorems.hex_42.hex_05.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_nil_ltIter
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.nil_ltIter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:07.936181+00:00
-- url     : https://prove2.me/theorems/42055f0e-bbcc-5699-91ec-3b5c5d4ef0ae
-- title:
--   QGal: nil lt Iter
-- statement:
--   The QGal construction uses the nil lt Iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L35-L42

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

theorem GlobalTheory.CompanionTheory.LTPer.QGal.nil_ltIter {A : Type} [CommRing A] (w : A) {q : ℕ} (hq : q ≠ 0) {y : A} (hy : IsNilpotent y) (n : ℕ) :
    IsNilpotent (ltIter w q n y) := by sorry
