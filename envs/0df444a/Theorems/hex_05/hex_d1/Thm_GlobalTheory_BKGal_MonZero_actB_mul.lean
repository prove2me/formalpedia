-- Prove2me | Theorems.hex_05.hex_d1.Thm_GlobalTheory_BKGal_MonZero_actB_mul
-- name    : GlobalTheory.BKGal.MonZero.actB_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:06.89802+00:00
-- url     : https://prove2.me/theorems/05d13dd7-83e3-5709-9d36-5b87d3870e35
-- title:
--   Mon Zero: act B mul
-- statement:
--   The Mon Zero construction uses the act B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisClassOfMonodromyEqZero.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisClassOfMonodromyEqZero.lean#L31-L39

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_2b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryMemCocyclesOddPrimeStatement
import Definitions.hex_b7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisEqMulKisinInfTameSemidirectStatement
import Definitions.hex_2c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisTensorLatticeEquivPeriodRingStatement
import Definitions.hex_2a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialCocycleMemLPowLatticeStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusPotentialCocycleClassStatement
import Definitions.hex_e0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisCoboundaryMemLatticeInvLOfMonodromyEqZeroStatement
import Definitions.hex_e0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleMemLatticeOnKummerTowerGaloisStatement
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisClassOfMonodromyEqZero
import Theorems.hex_47.hex_d6.Thm_GlobalTheory_CobCont_actB_mul
import Theorems.hex_5a.hex_5c.Thm_GlobalTheory_GalPot_actB_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.MonZero
variable {l : ℕ} [hl : Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O]
  [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.BKGal.MonZero.actB_mul (T : LocLat (Gl l) ℚ_[l] K O) (g h : Gl l) (x : TW (OB l O) T) :
    actB (sQ l) T (g * h) x = actB (sQ l) T g (actB (sQ l) T h x) := by sorry
