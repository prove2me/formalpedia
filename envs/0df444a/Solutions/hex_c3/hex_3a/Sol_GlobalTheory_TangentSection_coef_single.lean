-- Prove2me | solution 1 for GlobalTheory.TangentSection.coef_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:52:21.746916+00:00
-- url     : https://prove2.me/submissions/c89936f2-749a-4095-8994-b43bc24bc8fa

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Theorems.hex_9c.hex_a5.Thm_GlobalTheory_TangentSection_jpq_eq_diagonal
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentSection
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot GlobalTheory.QuadricSection
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.TangentSection
theorem _root_.solution (k : Fin P ⊕ Fin Q) (y : Sp P Q) :
    coef (Formalism.UG.Jpq P Q) (Pi.single k 1) (-y) = star (1 + y k) * (sg k : ℂ) := by
  rw [coef, jpq_eq_diagonal, dotProduct, Finset.sum_eq_single k]
  · simp [mulVec_diagonal]
  · intro b _ hb; simp [mulVec_diagonal, hb]
  · simp
end GlobalTheory.TangentSection
