-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.val_lt_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:50.476382+00:00
-- url     : https://prove2.me/submissions/d8ac21c9-f7a5-49b8-8a3c-29487d0f5b0e

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    la.valuation K (algebraMap (𝓞 K) K r) < 1 ↔ r ∈ la.asIdeal :=
  la.valuation_lt_one_iff_mem r
end GlobalTheory.CompanionTheory.Ar.Br.Dd
