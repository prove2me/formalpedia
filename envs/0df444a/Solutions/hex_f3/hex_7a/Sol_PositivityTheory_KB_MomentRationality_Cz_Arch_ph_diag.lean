-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Arch.ph_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:46:58.793844+00:00
-- url     : https://prove2.me/submissions/87bd2abc-22b5-4d16-b6cf-f214bddb03b0

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
import Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
import Theorems.hex_0a.hex_2c.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_apply
import Theorems.hex_44.hex_a4.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_e_alg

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
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Arch
theorem _root_.solution {w : InfinitePlace L} (hw : w.IsComplex) (γ : GL (Fin N) L) :
    ph hw ((Reduction.infAt w (AdelicGLn.diagonal L N γ) : GL (Fin N) w.Completion) :
      Matrix (Fin N) (Fin N) w.Completion) = (γ : Matrix (Fin N) (Fin N) L).map w.embedding := by
  ext i j
  rw [ph_apply, Matrix.map_apply, ← e_alg hw]
  rfl
end PositivityTheory.KB.MomentRationality.Cz.Arch
