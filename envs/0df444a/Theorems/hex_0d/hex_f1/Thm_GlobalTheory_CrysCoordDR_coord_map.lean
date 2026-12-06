-- Prove2me | Theorems.hex_0d.hex_f1.Thm_GlobalTheory_CrysCoordDR_coord_map
-- name    : GlobalTheory.CrysCoordDR.coord_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:17:56.597993+00:00
-- url     : https://prove2.me/theorems/0df1fee9-f75c-5d78-99c3-b3736f2874f3
-- title:
--   Crys Coord DR: coord map
-- statement:
--   The Crys Coord DR construction uses the coord map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrysLatticeBasisMemSumDeRhamFiltration.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrysLatticeBasisMemSumDeRhamFiltration.lean#L73-L83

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
open GlobalTheory GlobalTheory.CrysCoordDR
variable {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
  {B : Type} [CommRing B] [Algebra ℚ_[l] B]

theorem GlobalTheory.CrysCoordDR.coord_map {d : ℕ} (e : Module.Basis (Fin d) ℚ_[l] V) (s : Fin d) (f : V →ₗ[ℚ_[l]] V)
    (τ : B →ₗ[ℚ_[l]] B) (x : V ⊗[ℚ_[l]] B) :
    coord e s (AlgebraTensorModule.map f τ x) =
      ∑ r, LinearMap.toMatrix e e f s r • τ (coord e r x) := by sorry
