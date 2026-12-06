-- Prove2me | Theorems.hex_04.hex_b1.Thm_GlobalTheory_CrysCoordDR_toMatrix_basisQ
-- name    : GlobalTheory.CrysCoordDR.toMatrix_basisQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:17:56.52162+00:00
-- url     : https://prove2.me/theorems/04b1493f-9d2e-51bf-9603-2c5a307b7674
-- title:
--   Crys Coord DR: to Matrix basis Q
-- statement:
--   The Crys Coord DR construction uses the to Matrix basis Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrysLatticeBasisMemSumDeRhamFiltration.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrysLatticeBasisMemSumDeRhamFiltration.lean#L91-L108

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFilteredDeRhamComparisonStatement
import Definitions.hex_87.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysLatticeBasisMemSumDeRhamFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CrysCoordDR

theorem GlobalTheory.CrysCoordDR.toMatrix_basisQ {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] {G : Type} [Group G]
    {ρ : Representation ℚ_[l] G V} (L : Lattice (O := ℤ_[l]) ρ) {d : ℕ}
    (b : Module.Basis (Fin d) ℤ_[l] ↥L.T) (g : G) (s r : Fin d) :
    LinearMap.toMatrix (basisQ L.T L.span b) (basisQ L.T L.span b) (ρ g) s r =
      ((LinearMap.toMatrix b b (actT L g) s r : ℤ_[l]) : ℚ_[l]) := by sorry
