-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TwLev.mem_HQ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:15:38.155485+00:00
-- url     : https://prove2.me/submissions/7c0decf8-26ed-4ede-b5bd-982a053716be

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacter
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_SeeSaw_TwLev_coarseBlockIndex_eq_twoBlock
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev
variable {κ : Type} [CommRing κ] {n r b : ℕ}
namespace GlobalTheory.SeeSaw.TwLev
theorem _root_.solution (hn : n = r + b) (M : GL (Fin n) κ) : M ∈ HQ κ n r b ↔ M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r) := by
  show (M : Matrix (Fin n) (Fin n) κ).BlockTriangular (fun i : Fin n => coarse r [b] i.val) ↔
    (M : Matrix (Fin n) (Fin n) κ).BlockTriangular (Formalism.L2.DIV.blk2 r)
  rw [coarseBlockIndex_eq_twoBlock hn]
end GlobalTheory.SeeSaw.TwLev
