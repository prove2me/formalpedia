-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ReflList.mat_ext_hform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:34.554574+00:00
-- url     : https://prove2.me/submissions/5be8d14e-9856-4db8-94a4-c2ed0b6deff9

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_cb.hex_2f.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_hform_single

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
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
namespace GlobalTheory.CompanionTheory.SaGen.ReflList
theorem _root_.solution {G G' : Matrix (Fin M) (Fin M) R}
    (H : ∀ x y, hform c G x y = hform c G' x y) : G = G' := by
  ext i j
  rw [← hform_single c G i j, ← hform_single c G' i j, H]
end GlobalTheory.CompanionTheory.SaGen.ReflList
