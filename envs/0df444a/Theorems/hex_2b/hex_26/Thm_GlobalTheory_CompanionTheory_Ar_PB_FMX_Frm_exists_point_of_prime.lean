-- Prove2me | Theorems.hex_2b.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_exists_point_of_prime
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.exists_point_of_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:58:52.145561+00:00
-- url     : https://prove2.me/theorems/2b26306f-eefb-5758-ae8a-ec5e05a7133f
-- title:
--   Frm: exists point of prime
-- statement:
--   The Frm construction uses the exists point of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsComponentInChartRegular.lean#L16-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsComponentInChartRegular.lean#L16-L91

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_18.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegular
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_adjoin_eq
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_aeval_eq_dh_mul
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_exists_form
import Theorems.hex_a0.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_X
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_Wp_iff
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff
import Theorems.hex_68.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_regAt_iff
import Theorems.hex_6a.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_eval__eq_dh_mul_3198e7f6dbce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
open GlobalTheory.CompanionTheory.Ar.TiePrimes (dh mem_coord_iff homog_X eval₂_eq_dh_mul exists_form aeval_eq_dh_mul adjoin_eq
  mem_Wp_iff regAt_iff)

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.exists_point_of_prime : ∀ {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {K : Type} [Fintype K]
    {J : K → Type} [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (tie : CoordTie ℤ ξ (seg y)) (Q : Ideal (MRing J))
    (hQ : Q.IsPrime) (hle : mCoordIdeal y ≤ Q) (c : ∀ k, J k)
    (hc : ∀ k, (MvPolynomial.X ⟨k, c k⟩ : MRing J) ∉ Q),
    ∃ P : Cpt ξ, InChart ξ (seg y) c P ∧ ∀ a ∈ regAt ξ P, RegAt y Q a := by sorry
