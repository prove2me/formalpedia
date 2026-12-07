-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.subsingleton_of_filt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:11.41246+00:00
-- url     : https://prove2.me/submissions/433da7b6-06ef-4759-85ab-1e1ef45f5d55

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_6b.hex_13.Thm_PositivityTheory_RgUd_Prod_Pos2_filt_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution {F : ℕ → Subrepresentation ρ} {ℓ : ℕ} (h0 : F 0 = ⊤) (hl : F (ℓ + 1) = ⊥)
    (h : ∀ i ≤ ℓ, F i = F (i + 1)) : Subsingleton V := by
  have h1 := filt_const h (ℓ + 1) le_rfl
  rw [hl, h0] at h1
  have h2 : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h1
  constructor
  intro a b
  have ha : a ∈ (⊥ : Submodule ℂ V) := h2 ▸ Submodule.mem_top
  have hb : b ∈ (⊥ : Submodule ℂ V) := h2 ▸ Submodule.mem_top
  rw [(Submodule.mem_bot ℂ).1 ha, (Submodule.mem_bot ℂ).1 hb]
end PositivityTheory.RgUd.Prod.Pos2
