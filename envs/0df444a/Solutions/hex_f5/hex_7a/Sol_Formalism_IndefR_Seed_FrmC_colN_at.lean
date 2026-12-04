-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.colN_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:43:27.328194+00:00
-- url     : https://prove2.me/submissions/12092da8-469b-42e7-adaf-fa4b62e7b5bd

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_d1.hex_42.Thm_Formalism_IndefR_Seed_FrmC_column_eq_scaled_adapted_vector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution {D : D7} {pz lam : D.host.E} (Pg : Finset (Pl D.host.E)) (j : ℕ) (PP : Pl D.host.E) (i : ℕ)
    (hi : i < D.R.m - 1 - j) (r : ℕ) :
    colN D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scAt D Pg j PP) pz (D.R.k + i) r =
      scAt D Pg j PP i * adaptedVectorOnIndices (D.R.N j) (D.R.m - 1 - j) lam (star lam) pz i r := by
  rw [column_eq_scaled_adapted_vector _ _ _ _ _ _ _ hi]
end Formalism.IndefR.Seed.FrmC
