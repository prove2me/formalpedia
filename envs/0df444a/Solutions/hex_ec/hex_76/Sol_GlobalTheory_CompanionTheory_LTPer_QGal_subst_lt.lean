-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.QGal.subst_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:41:13.281777+00:00
-- url     : https://prove2.me/submissions/383192a3-45e1-4849-a7d2-780fdda44fa8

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
namespace GlobalTheory.CompanionTheory.LTPer.QGal
theorem _root_.solution {a : PowerSeries C} (ha : PowerSeries.HasSubst a) (π : R) (q : ℕ) :
    (PowerSeries.subst a (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) : PowerSeries C)
      = PowerSeries.C (algebraMap R C π) * a + a ^ q := by
  rw [PowerSeries.subst_add ha, PowerSeries.subst_pow ha, PowerSeries.subst_X ha,
    ← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul ha, PowerSeries.subst_X ha,
    ← PowerSeries.smul_eq_C_mul, algebraMap_smul]
end GlobalTheory.CompanionTheory.LTPer.QGal
