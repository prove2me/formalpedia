-- Prove2me | Theorems.hex_01.hex_e7.Thm_GroundTheory_Global_Elliptic_exists_mem_maximalIdeal_invConst
-- name    : GroundTheory.Global.Elliptic.exists_mem_maximalIdeal_invConst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:41.093597+00:00
-- url     : https://prove2.me/theorems/01e73eef-8431-5f9b-b70c-4f3ea7b3c304
-- title:
--   Elliptic: exists mem maximal Ideal inv Const
-- statement:
--   The Elliptic construction uses the exists mem maximal Ideal inv Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/FrobeniusAtPrimes.lean#L259-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/FrobeniusAtPrimes.lean#L259-L319

import Mathlib
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Definitions.hex_e8.hex_e9.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesLocal
import Definitions.hex_6b.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_BadPrimesFinite
import Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain IsLocalRing Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K] {L : IntermediateField K ℂ} [NumberField L]
include hK

theorem GroundTheory.Global.Elliptic.exists_mem_maximalIdeal_invConst (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔓 : HeightOneSpectrum (𝓞 L)) [𝔓.asIdeal.LiesOver 𝔭.asIdeal]
    {W W' : WeierstrassCurve (localizationAt L 𝔓)} [W.IsElliptic] [W'.IsElliptic]
    (hEW : Nonempty (isogEnd ((W.baseChange L).baseChange ℂ) ≃+* 𝓞 K))
    (φ : Isogeny (W.baseChange L) (W'.baseChange L))
    (hφ : (homConstSet ((W.baseChange L).baseChange ℂ) ((W'.baseChange L).baseChange ℂ) : Set ℂ) =
      (algebraMap L ℂ (invConst φ) * ·) ''
        idealLattice (algebraMap K ℂ) (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) :
    ∃ c ∈ maximalIdeal (localizationAt L 𝔓), algebraMap (localizationAt L 𝔓) L c = invConst φ := by sorry
