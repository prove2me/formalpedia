-- Prove2me | solution 1 for GlobalTheory.BSP.CoverBC.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:44:02.395642+00:00
-- url     : https://prove2.me/submissions/e888d97a-0f53-4f80-a4cd-aedd437372ce

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismPushoutModAdicPowUniversalStatement
import Definitions.hex_5b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableAndCoverPrismHomOfPushout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.CoverBC
variable {l : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.BSP.CoverBC
theorem _root_.solution {P P' : Obj l R} {a b : Hom P P'} (h : a.f = b.f) : a = b := by
  cases a; cases b; cases h; rfl
end GlobalTheory.BSP.CoverBC
