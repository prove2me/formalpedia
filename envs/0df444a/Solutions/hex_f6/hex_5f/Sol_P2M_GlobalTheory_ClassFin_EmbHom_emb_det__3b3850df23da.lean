-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_EmbHom_emb_det__3b3850df23da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:27.332805+00:00
-- url     : https://prove2.me/submissions/eb5a0f09-dc98-4bfc-b947-2dbf310121f2

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
import Theorems.hex_82.hex_a9.Thm_P2M_GlobalTheory_ClassFin_EmbHom_res_one__5f3aef5a3aba
import Theorems.hex_43.hex_db.Thm_P2M_GlobalTheory_ClassFin_EmbHom_res_mul__eed80b42dc89

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)
namespace GlobalTheory.ClassFin.EmbHom
theorem _root_.solution (g : GL κ A) : (emb b g).det = 1 := by
  unfold emb
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (n := Unit), Matrix.of_apply, ← Matrix.det_mul, ← res_mul',
    Units.mul_inv, res_one', Matrix.det_one]
end GlobalTheory.ClassFin.EmbHom
