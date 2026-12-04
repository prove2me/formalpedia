-- Prove2me | solution 1 for GlobalTheory.WeakClosed.coords_sum_one_tmul_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:10:55.27373+00:00
-- url     : https://prove2.me/submissions/b3b9701b-dd87-4a43-9dd0-f0f90e9ed273

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_36.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordsOneTmulSmul
import Definitions.hex_9f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootPowIdealsTendstoZeroWeakTopStatement
import Definitions.hex_c4.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowInclRSmulMem
import Theorems.hex_ba.hex_68.Thm_GlobalTheory_WeakTop_coords_one_tmul_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.WeakClosed
namespace GlobalTheory.WeakClosed
theorem _root_.solution {R O W T ι κ : Type} [CommRing R] [CommRing O] [Algebra R O] [CommRing W]
    [Algebra R W] [AddCommGroup T] [Module O T] [Module R T] [IsScalarTower R O T] [Fintype ι]
    [DecidableEq ι] [Fintype κ] (b : Module.Basis ι R T) (w : κ → W) (Y : κ → (O ⊗[R] W) ⊗[O] T)
    (i : ι) :
    GlobalTheory.WeakTop.coords W O b (∑ α, ((1 : O) ⊗ₜ[R] w α) • Y α) i =
      ∑ α, w α * GlobalTheory.WeakTop.coords W O b (Y α) i := by
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun α _ => GlobalTheory.WeakTop.coords_one_tmul_smul b _ _ i
end GlobalTheory.WeakClosed
