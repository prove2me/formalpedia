-- Prove2me | Theorems.hex_0c.hex_db.Thm_P2M_Formalism_MainNotions_BridgeLemma__mul_mem_one_submodule_2672c11bf1ee
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mul_mem_one_submodule_2672c11bf1ee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:06.480222+00:00
-- url     : https://prove2.me/theorems/0cdb6e13-2e22-5f5c-85c5-fef9f3c341ec
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mul mem one submodule 2672c11bf1ee: P2 M Formalism Main Notions Bridge Lemma  mul mem one submodule 2672c11bf1ee
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mul mem one submodule 2672c11bf1ee construction uses the P2 M Formalism Main Notions Bridge Lemma  mul mem one submodule 2672c11bf1ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/MemSupIsotropicOfDualPairing.lean#L21-L25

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

theorem P2M_Formalism_MainNotions_BridgeLemma__mul_mem_one_submodule_2672c11bf1ee {s t : E} (hs : s ∈ (1 : Submodule (𝓞 E) E)) (h : t ∈ (1 : Submodule (𝓞 E) E)) :
    s * t ∈ (1 : Submodule (𝓞 E) E) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mul_mem_one_submodule» := P2M_Formalism_MainNotions_BridgeLemma__mul_mem_one_submodule_2672c11bf1ee
