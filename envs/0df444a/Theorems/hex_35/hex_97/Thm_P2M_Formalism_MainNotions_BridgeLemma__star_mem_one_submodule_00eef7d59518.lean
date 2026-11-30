-- Prove2me | Theorems.hex_35.hex_97.Thm_P2M_Formalism_MainNotions_BridgeLemma__star_mem_one_submodule_00eef7d59518
-- name    : P2M_Formalism_MainNotions_BridgeLemma__star_mem_one_submodule_00eef7d59518
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:53.935055+00:00
-- url     : https://prove2.me/theorems/3597c6f1-fae6-544d-9df0-f5e3856c5f3d
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  star mem one submodule 00eef7d59518: P2 M Formalism Main Notions Bridge Lemma  star mem one submodule 00eef7d59518
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  star mem one submodule 00eef7d59518 construction uses the P2 M Formalism Main Notions Bridge Lemma  star mem one submodule 00eef7d59518 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L16-L19

import Definitions.hex_10.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_OrthLatticeIsIntegralOfUnimodular
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MemSupIsotropicOfDualPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem P2M_Formalism_MainNotions_BridgeLemma__star_mem_one_submodule_00eef7d59518 {t : E} (h : t ∈ (1 : Submodule (𝓞 E) E)) : star t ∈ (1 : Submodule (𝓞 E) E) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«star_mem_one_submodule» := P2M_Formalism_MainNotions_BridgeLemma__star_mem_one_submodule_00eef7d59518
