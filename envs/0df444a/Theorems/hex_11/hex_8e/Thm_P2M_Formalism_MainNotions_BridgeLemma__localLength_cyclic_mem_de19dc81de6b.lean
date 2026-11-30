-- Prove2me | Theorems.hex_11.hex_8e.Thm_P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_mem_de19dc81de6b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_mem_de19dc81de6b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:07.565132+00:00
-- url     : https://prove2.me/theorems/118ef1df-f60b-525d-8faa-022b14dbf115
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  local Length cyclic mem de19dc81de6b: P2 M Formalism Main Notions Bridge Lemma  local Length cyclic mem de19dc81de6b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  local Length cyclic mem de19dc81de6b construction uses the P2 M Formalism Main Notions Bridge Lemma  local Length cyclic mem de19dc81de6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L75-L85

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_d0.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatDetSqOfCyclicDualQuotient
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LatticeGluingRadicals
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_mem_de19dc81de6b {A B : Submodule (𝓞 E) S.V} {t : 𝓞 E}
    (e : (A ⧸ B.comap A.subtype) ≃ₗ[𝓞 E] (𝓞 E ⧸ Ideal.span {t})) (P : Ideal (𝓞 E)) (hP : P.IsMaximal) (ht : t ∈ P)
    (ht2 : t ∉ P ^ 2) : haveI := hP.isPrime; Formalism.HermitianLatticesTheory.locLen P A B = 1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«localLength_cyclic_mem» := P2M_Formalism_MainNotions_BridgeLemma__localLength_cyclic_mem_de19dc81de6b
