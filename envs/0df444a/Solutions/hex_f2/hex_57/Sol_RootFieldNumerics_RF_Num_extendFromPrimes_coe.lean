-- Prove2me | solution 1 for RootFieldNumerics.RF.Num.extendFromPrimes_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:15.945486+00:00
-- url     : https://prove2.me/submissions/92e608d1-7e77-4121-bb6c-a349b8986e68

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_NormEqOneOfValuationEqOne
import Definitions.hex_ff.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsExtDegreeAdelicStatement
import Definitions.hex_3f.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_DifferentIdealLogSumRootDiscriminantStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_a5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumEmbeddingsBaseChangeStatement
import Definitions.hex_dd.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SqrtDiscriminantBoundsCmFieldStatement
import Definitions.hex_dd.hex_f1.Def_Development_WeilBound_CoreStatements_FlagImmersions_LogIdealNonpos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.Num
namespace RootFieldNumerics.RF.Num
theorem _root_.solution (g : Nat.Primes → ℝ) (ℓ : Nat.Primes) : extP g ℓ = g ℓ := dif_pos ℓ.2
end RootFieldNumerics.RF.Num
