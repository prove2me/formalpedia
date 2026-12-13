-- Prove2me | solution 2 for GlobalTheory.GLTwoHecke.BlockLevi.blkGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:01.261816+00:00
-- url     : https://prove2.me/submissions/227d1c21-7ddb-41e4-bb0e-cd6cbc2ef026

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_43.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbeddingLeviMembership
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.IdTorus GlobalTheory.GLTwoHecke
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut (IsMaxCpt)
open GlobalTheory.StdPar
noncomputable section
open GlobalTheory GlobalTheory.GLTwoHecke GlobalTheory.GLTwoHecke.BlockLevi
variable {A : Type} [CommRing A]
theorem solution {m : ℕ} (hm : 2 ≤ m) (h : GL (Fin 2) A) : (blkGL hm h).1 = blk m h.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold blkGL; try unfold blk; first | rfl | simp_all | ring | omega | grind | aesop)
