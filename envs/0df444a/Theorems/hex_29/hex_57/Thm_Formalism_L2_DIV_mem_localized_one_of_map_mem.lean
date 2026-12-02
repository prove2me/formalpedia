-- Prove2me | Theorems.hex_29.hex_57.Thm_Formalism_L2_DIV_mem_localized_one_of_map_mem
-- name    : Formalism.L2.DIV.mem_localized_one_of_map_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:05.076645+00:00
-- url     : https://prove2.me/theorems/29579c30-238b-5b09-bd0c-abcf20ecc3cc
-- title:
--   DIV: mem localized one of map mem
-- statement:
--   The DIV construction uses the mem localized one of map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L508-L554
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L508-L554

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')

theorem Formalism.L2.DIV.mem_localized_one_of_map_mem (w' : HeightOneSpectrum (𝓞 K')) {x : K}
    (h : j x ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (1 : Submodule (𝓞 K') K')) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal (1 : Submodule (𝓞 K) K) := by sorry
