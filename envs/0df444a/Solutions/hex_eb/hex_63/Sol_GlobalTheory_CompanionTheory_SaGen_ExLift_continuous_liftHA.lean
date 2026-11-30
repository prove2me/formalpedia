-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ExLift.continuous_liftHA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:18:52.572371+00:00
-- url     : https://prove2.me/submissions/bb386afb-bc35-4bbf-bec8-b9a40a8ae418

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
import Theorems.hex_45.hex_55.Thm_GlobalTheory_CompanionTheory_SaGen_ExLift_continuous_iB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ExLift
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]
namespace GlobalTheory.CompanionTheory.SaGen.ExLift
theorem _root_.solution [IsTopologicalRing K] [Module.Finite F E] (P : PlaceMap F K) (σ : E →ₐ[F] E) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) : Continuous (liftHA P σ J) := by
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (K ⊗[F] E) := IsModuleTopology.isTopologicalRing K _
  haveI : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hi : Continuous (iBa (E := E) P) := continuous_iB P
  have hm : Continuous (liftH (M := M) (iBa P) (iBa_mul (E := E) P)) := by
    refine continuous_matrix fun a b => ?_
    change Continuous fun X : Matrix (Fin M) (Fin M) (K ⊗[F] E) =>
      (1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) a b + iBa P (X a b - (1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)) a b)
    exact continuous_const.add (hi.comp ((continuous_id.matrix_elem a b).sub continuous_const))
  have hu : Continuous (liftGL (E := E) P M) := Continuous.units_map _ hm
  exact Continuous.subtype_mk (hu.comp continuous_subtype_val) _
end GlobalTheory.CompanionTheory.SaGen.ExLift
