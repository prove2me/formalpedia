-- Prove2me | Theorems.hex_08.hex_e5.Thm_UpperTheory_exists_pkgCs_of_degree_bound_at_inert_primes
-- name    : UpperTheory.exists_pkgCs_of_degree_bound_at_inert_primes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:31.589226+00:00
-- url     : https://prove2.me/theorems/08e58b06-40f0-5ecc-85ee-ec22561cec3d
-- title:
--   Upper Theory: exists pkg Cs of degree bound at inert primes
-- statement:
--   The Upper Theory construction uses the exists pkg Cs of degree bound at inert primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsPkgCsOfDegreeBoundAtInertPrimes.lean#L195-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsPkgCsOfDegreeBoundAtInertPrimes.lean#L195-L317

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_33.hex_57.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsOrbitLabellingAtInertPrimeOfOddOrder
import Definitions.hex_ab.hex_27.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlace
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConj
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsPkgCsOfDegreeBoundAtInertPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth UpperTheory.G2 NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory.OrbitFamilyRestriction

theorem UpperTheory.exists_pkgCs_of_degree_bound_at_inert_primes :
    (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H)
    (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)],
    (AllPts Xo c fun N j l pl a nW ν => N.cls l = PrimeClass.inertClass → Odd (N.ordP l) → ∀ T θ0 C1 : ℝ,
      RF.DegHyp2 (parOf N j l) (gapW N pl a) T θ0 (restOf N Dw pl a) C1 →
      N.R.f * ((RF.i0 N.R.k l + 1) * (N.R.k - 1) + 4 * N.R.r) ≤ nW →
      ∃ Pk : PkgCs (parOf N j l) l C1, Pk.T = T ∧ Pk.ν = ν) ∧
    (AllPts Xo c fun N j l _ a nW ν => N.cls l = PrimeClass.inertClass → Odd (N.ordP l) → (∀ z, 0 ≤ N.w j z) →
      ∀ s : ℕ, (∀ τ, 0 < Dw.mult τ → a (τ, 0) ≤ s * (l - 1)) → 4 * N.R.r * s * N.R.f ≤ nW →
      ∃ Pk : PkgZeroCs (parOf N j l) l, Pk.ν = ν) := by sorry
