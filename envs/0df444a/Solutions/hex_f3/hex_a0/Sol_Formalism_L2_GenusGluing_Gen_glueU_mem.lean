-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.glueU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:35:00.625646+00:00
-- url     : https://prove2.me/submissions/2d79cbee-b4e4-46f4-802e-a190af3210dd

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Theorems.hex_ac.hex_0c.Thm_Formalism_L2_GenusGluing_Gen_glueU_val
import Theorems.hex_cd.hex_df.Thm_Formalism_L2_GenusGluing_Gen_cT_glueM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {A : Type} [CommRing A] {m : Type} [Fintype m] [DecidableEq m]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (σ : A →+* A) {e : A} (he : e * e = e) (hσ : σ e = e) {g : GL m A}
    (hg : g ∈ Formalism.UG.UJ σ (1 : Matrix m m A)) : glueU he g ∈ Formalism.UG.UJ σ (1 : Matrix m m A) := by
  have hg' : Formalism.UG.cT σ (g : Matrix m m A) * 1 * (g : Matrix m m A) = 1 := hg
  show Formalism.UG.cT σ ((glueU he g : GL m A) : Matrix m m A) * 1 * ((glueU he g : GL m A) : Matrix m m A) = 1
  rw [glueU_val, cT_glueM σ hσ, Matrix.mul_one, glueM_mul he]
  rw [Matrix.mul_one] at hg'
  rw [hg', glueM_one]
end Formalism.L2.GenusGluing.Gen
