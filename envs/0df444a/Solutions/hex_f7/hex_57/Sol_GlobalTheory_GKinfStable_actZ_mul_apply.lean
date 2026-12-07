-- Prove2me | solution 1 for GlobalTheory.GKinfStable.actZ_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:04.713686+00:00
-- url     : https://prove2.me/submissions/c624ee48-f3d4-4f03-95c7-676fb5bc69e9

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGaloisStatement
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismGaloisLiftIsPrismHomStatement
import Definitions.hex_77.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversTameActsRingEndoWittPowerSeriesStatement
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerTowerGaloisPreservesBreuilKisinModule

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
noncomputable section
open GlobalTheory GlobalTheory.GKinfStable
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.GKinfStable
theorem _root_.solution {LL : FinExt l} (T : QLat LL) (g h : Gl l) (x : ↥T.L.T) :
    letI := zlLat T
    actZ T g (actZ T h x) = actZ T (g * h) x :=
  Subtype.ext (LinearMap.congr_fun (map_mul T.ρ g h) (x : T.V)).symm
end GlobalTheory.GKinfStable
