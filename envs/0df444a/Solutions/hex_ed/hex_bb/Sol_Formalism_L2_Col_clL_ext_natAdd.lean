-- Prove2me | solution 1 for Formalism.L2.Col.clL_ext_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:10:31.552953+00:00
-- url     : https://prove2.me/submissions/753badb6-b21b-4734-8159-cd929ed08526

import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainLawExt
import Theorems.hex_56.hex_40.Thm_Formalism_L2_Col_clL_ext_apply
import Theorems.hex_67.hex_8e.Thm_Formalism_L2_Col_ciExtM_natAdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (c : ℕ) (κ : Sp E n ≃ₗ[E] Sp E n) (v : Sp E (n + c)) (i : Fin c) :
    clL_ext c κ v (Fin.natAdd n i) = v (Fin.natAdd n i) := by
  rw [clL_ext_apply, ciExtM_natAdd]
end Formalism.L2.Col
