-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.mem_of_div_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:29.769132+00:00
-- url     : https://prove2.me/submissions/a6d6ebb6-8f24-409e-b7bd-eb0e3f27e068

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
import Theorems.hex_bb.hex_52.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_uniformizer_mem
import Theorems.hex_06.hex_60.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_one_apply_mem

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
theorem _root_.solution {ι : Type} [DecidableEq ι] {c : ℕ} {A : Matrix ι ι F}
    (h : Div c (A - 1)) (i j : ι) : A i j ∈ 𝒪[F] := by
  obtain ⟨y, hy, e⟩ := h i j
  have : A i j = (uniformizer F : F) ^ c * y + (1 : Matrix ι ι F) i j := by
    rw [← e, Matrix.sub_apply, sub_add_cancel]
  rw [this]
  exact Subring.add_mem _ (Subring.mul_mem _ (Subring.pow_mem _ uniformizer_mem _) hy)
    (one_apply_mem i j)
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
