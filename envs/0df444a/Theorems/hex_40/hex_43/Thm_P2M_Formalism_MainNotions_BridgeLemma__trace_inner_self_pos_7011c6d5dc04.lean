-- Prove2me | Theorems.hex_40.hex_43.Thm_P2M_Formalism_MainNotions_BridgeLemma__trace_inner_self_pos_7011c6d5dc04
-- name    : P2M_Formalism_MainNotions_BridgeLemma__trace_inner_self_pos_7011c6d5dc04
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:53.973174+00:00
-- url     : https://prove2.me/theorems/404382f9-7182-56f3-8d50-82a6e4919e77
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  trace inner self pos 7011c6d5dc04: P2 M Formalism Main Notions Bridge Lemma  trace inner self pos 7011c6d5dc04
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  trace inner self pos 7011c6d5dc04 construction uses the P2 M Formalism Main Notions Bridge Lemma  trace inner self pos 7011c6d5dc04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfFibreStructure.lean#L47-L60

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__trace_inner_self_pos_7011c6d5dc04 {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K) (hp : IsPosDef h) (x : V) (hx : x ≠ 0) :
    0 < Algebra.trace ℚ K (h x x) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«trace_inner_self_pos» := P2M_Formalism_MainNotions_BridgeLemma__trace_inner_self_pos_7011c6d5dc04
