-- Prove2me | solution 3 for GlobalTheory.Mem.Vol.Scale.Sorts.umat_equiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:58:19.154725+00:00
-- url     : https://prove2.me/submissions/f2f7849b-0b20-4a15-a557-4371e5d2bf9a

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_2c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Imports
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory NumberField GlobalTheory.Mem.Vol Matrix Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Vol.Scale
variable {n P Q : ℕ} {ε : Fin n → Bool}
theorem solution {e : Fin P ⊕ Fin Q ≃ Fin n} (h : Sorts ε e) (g : UpqT P Q) :
    umat (h.equiv g) = Matrix.reindex e e (UpqT.mat g) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold umat; try unfold h.equiv; try unfold Matrix.reindex; first | rfl | omega | ring | norm_num | simp_all | grind)
