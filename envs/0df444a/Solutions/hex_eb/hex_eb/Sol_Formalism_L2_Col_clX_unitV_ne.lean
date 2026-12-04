-- Prove2me | solution 1 for Formalism.L2.Col.clX_unitV_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:25:10.304413+00:00
-- url     : https://prove2.me/submissions/3bfb2b22-7941-47bc-8151-a31e968c9bc4

import Definitions.hex_ca.hex_75.Def_Formalism_LocalToGlobal_Columns_ChainLawLev
import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {a : E} (hU : IsUnit (redP P a)) : LocE.unitV χ a ≠ 0 := by
  unfold LocE.unitV
  rw [dif_pos hU]
  exact Units.ne_zero _
end Formalism.L2.Col
