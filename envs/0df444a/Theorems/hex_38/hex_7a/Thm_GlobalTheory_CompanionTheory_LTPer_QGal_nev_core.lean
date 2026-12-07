-- Prove2me | Theorems.hex_38.hex_7a.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_nev_core
-- name    : GlobalTheory.CompanionTheory.LTPer.QGal.nev_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:55.991631+00:00
-- url     : https://prove2.me/theorems/387a3aec-933b-5777-b7e8-164dd47871a6
-- title:
--   QGal: nev core
-- statement:
--   The QGal construction uses the nev core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateCommutingSeriesUnique.lean#L115-L125

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C]

theorem GlobalTheory.CompanionTheory.LTPer.QGal.nev_core {y u c s : C} (hy : IsNilpotent y) (π : R) (q : ℕ) (hq : q ≠ 0)
    (hqs : (q : C) = algebraMap R C π * s) {φ : PowerSeries R}
    (h0 : PowerSeries.constantCoeff φ = 0)
    (hc : PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R)
      = PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ) (n : ℕ)
    (h1 : nev y φ - u = algebraMap R C π * c) (hw : algebraMap R C π ^ (n + 1) = 0) :
    nev (ltIter (algebraMap R C π) q n y) φ = ltIter (algebraMap R C π) q n u := by sorry
