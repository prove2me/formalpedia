-- Prove2me | Theorems.hex_19.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_locP_mulLat_le
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_locP_mulLat_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:05:05.361788+00:00
-- url     : https://prove2.me/theorems/1912e1e2-0568-51d9-b770-a16cc9a13679
-- title:
--   Local Lattice Bases: rlv loc P mul Lat le
-- statement:
--   The Local Lattice Bases construction uses the rlv loc P mul Lat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L235-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L235-L246

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_locP_mulLat_le {n : ℕ} (P : Ideal (𝓞 E)) [P.IsPrime] (g : Matrix (Fin n) (Fin n) E)
    {M N : Submodule (𝓞 E) (Fin n → E)} (h : Formalism.HermitianLatticesTheory.localization₂ P M ≤ Formalism.HermitianLatticesTheory.localization₂ P N) :
    Formalism.HermitianLatticesTheory.localization₂ P (mulLat g M) ≤ Formalism.HermitianLatticesTheory.localization₂ P (mulLat g N) := by sorry
