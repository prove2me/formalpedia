-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.lat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:55:06.139274+00:00
-- url     : https://prove2.me/submissions/05912136-1a27-4638-9c44-b5a6523d103b

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
import Theorems.hex_bb.hex_52.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_uniformizer_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
theorem _root_.solution {m M M' : ℕ} (h : M ≤ M') : lat F m M ⊆ lat F m M' := by
  intro x hx i
  have : (uniformizer F : F) ^ M' * x i =
      (uniformizer F : F) ^ (M' - M) * ((uniformizer F : F) ^ M * x i) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [this]
  exact Subring.mul_mem _ (Subring.pow_mem _ uniformizer_mem _) (hx i)
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
