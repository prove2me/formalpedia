-- Prove2me | Theorems.hex_01.hex_b3.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_localization_mono__2d0cd1f63277
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_localization_mono__2d0cd1f63277
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:07.892971+00:00
-- url     : https://prove2.me/theorems/01b3d338-3a94-5f55-b8fd-3b99eef540b1
-- title:
--   P2 M Formalism L2 Global Theory Theory Local Lattice Bases localization mono  2d0cd1f63277: P2 M Formalism L2 Global Theory Theory Local Lattice Bases localization mono  2d0cd1f63277
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Local Lattice Bases localization mono  2d0cd1f63277 construction uses the P2 M Formalism L2 Global Theory Theory Local Lattice Bases localization mono  2d0cd1f63277 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PDnDil.lean#L99-L103

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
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
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_localization_mono__2d0cd1f63277 (P : Ideal (𝓞 E)) [P.IsPrime] {n : ℕ} {M N : Submodule (𝓞 E) (Fin n → E)} (h : M ≤ N) :
    Formalism.HermitianLatticesTheory.localization₂ P M ≤ Formalism.HermitianLatticesTheory.localization₂ P N := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«LocalLatticeBases».«localization_mono₂» := P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_localization_mono__2d0cd1f63277
