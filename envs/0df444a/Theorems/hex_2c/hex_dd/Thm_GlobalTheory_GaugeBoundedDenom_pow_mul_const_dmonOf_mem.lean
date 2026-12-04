-- Prove2me | Theorems.hex_2c.hex_dd.Thm_GlobalTheory_GaugeBoundedDenom_pow_mul_const_dmonOf_mem
-- name    : GlobalTheory.GaugeBoundedDenom.pow_mul_const_dmonOf_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:27.935702+00:00
-- url     : https://prove2.me/theorems/2cddd71e-928a-562e-b53f-1ff8eef466f1
-- title:
--   Gauge Bounded Denom: pow mul const dmon Of mem
-- statement:
--   The Gauge Bounded Denom construction uses the pow mul const dmon Of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L76-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L76-L150

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_55.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SigCancel
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartCanonGaugeCongr
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSymmBalancedCongrOfSeparability
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
import Definitions.hex_e8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinearLogFormEvalZeroRightEqZero
import Definitions.hex_cd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCanonGaugeNabValBoundedDenom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeBoundedDenom
variable {R k : Type} [CommRing R] [CommRing k] [Algebra ℚ k] {φ : R →+* k} {d : ℕ}

theorem GlobalTheory.GaugeBoundedDenom.pow_mul_const_dmonOf_mem {F : Pt k 2 d} (iF : IP φ F) {ι : Type} [Fintype ι] (U : ι → Fin d → k)
    (hu : ∀ l i, U l i ∈ φ.range) (δ : k) (hδ : δ ∈ φ.range) (q : PS k 1 d) (q0 : constantCoeff q = 0)
    (q1 : ∀ l, constantCoeff (Dof F (U l) q) = 0)
    (q2 : ∀ l l', C δ * Dof F (U l) (Dof F (U l') q) ∈ IntS φ 1 d) (m : ℕ) (f : PS k 1 d)
    (hf : f ∈ IntS φ 1 d) (α : ι →₀ ℕ) :
    δ ^ α.degree * constantCoeff (DmonOf F U α (f * FB.expS k ((m : k) • q))) ∈ φ.range := by sorry
