-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.LocGen.span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:11:28.96892+00:00
-- url     : https://prove2.me/submissions/4ccaa9e0-40ee-46c3-8020-757a2132be03

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.MainNotions.BridgeLemma
namespace LocGen
theorem _root_.solution {c : E} (hc : c ≠ 0) : LocGen p (FractionalIdeal.spanSingleton (𝓞 E)⁰ c) c := by
  refine ⟨hc, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    rw [FractionalIdeal.mem_spanSingleton] at hax
    obtain ⟨z, hz⟩ := hax
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨z, ?_⟩
    rw [Algebra.smul_def] at hz
    rw [← mul_div_assoc, ← hz]
    field_simp
  · rintro ⟨a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    rw [FractionalIdeal.mem_one_iff] at hax
    obtain ⟨z, hz⟩ := hax
    rw [FractionalIdeal.mem_spanSingleton]
    refine ⟨z, ?_⟩
    rw [Algebra.smul_def, hz]
    field_simp
end LocGen
end Formalism.MainNotions.BridgeLemma
