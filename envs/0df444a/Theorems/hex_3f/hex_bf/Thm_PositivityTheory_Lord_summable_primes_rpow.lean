-- Prove2me | Theorems.hex_3f.hex_bf.Thm_PositivityTheory_Lord_summable_primes_rpow
-- name    : PositivityTheory.Lord.summable_primes_rpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:54.742542+00:00
-- url     : https://prove2.me/theorems/3fbf71c6-1af4-5a14-97e7-87302b8f9179
-- title:
--   Lord: summable primes rpow
-- statement:
--   The Lord construction uses the summable primes rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/SummablePrimesRpow.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/SummablePrimesRpow.lean#L55-L64

import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
import Definitions.hex_00.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneSubRePosOfNormLeHalf
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open PositivityTheory PositivityTheory.Lord

theorem PositivityTheory.Lord.summable_primes_rpow (K : Type) [Field K] [NumberField K] (σ : ℝ) (hσ : 1 < σ) :
    Summable fun P : HeightOneSpectrum (𝓞 K) => ((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (-σ) := by sorry
