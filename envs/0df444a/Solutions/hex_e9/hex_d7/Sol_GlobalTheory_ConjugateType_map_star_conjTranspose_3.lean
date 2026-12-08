-- Prove2me | solution 3 for GlobalTheory.ConjugateType.map_star_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:28.508996+00:00
-- url     : https://prove2.me/submissions/b06d1bdc-f448-466e-92e5-f89f5cca1d22

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
theorem solution {k : ℕ} (a : Matrix (Fin k) (Fin k) ℂ) : (a.map star)ᴴ = aᴴ.map star := by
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
  | (try unfold a.map; try unfold star; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
