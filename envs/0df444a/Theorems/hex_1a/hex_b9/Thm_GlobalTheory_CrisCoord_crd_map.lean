-- Prove2me | Theorems.hex_1a.hex_b9.Thm_GlobalTheory_CrisCoord_crd_map
-- name    : GlobalTheory.CrisCoord.crd_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:51:20.210985+00:00
-- url     : https://prove2.me/theorems/1ab912de-de28-5cb4-8b60-2d3e8466889b
-- title:
--   Cris Coord: crd map
-- statement:
--   The Cris Coord construction uses the crd map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeBasisSpanInvariants.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeBasisSpanInvariants.lean#L30-L41

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bc.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisSpanTensorBcrisRatStatement
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeBasisSpanInvariants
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
open GlobalTheory GlobalTheory.CrisCoord
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]
  {B : Type} [CommRing B] [Algebra F B] {d : ℕ}

theorem GlobalTheory.CrisCoord.crd_map (bV : Module.Basis (Fin d) F V) (r : Fin d) (f : V →ₗ[F] V) (σ : B →ₗ[F] B)
    (z : V ⊗[F] B) :
    crd bV r (AlgebraTensorModule.map f σ z) =
      ∑ s, LinearMap.toMatrix bV bV f r s • σ (crd bV s z) := by sorry
