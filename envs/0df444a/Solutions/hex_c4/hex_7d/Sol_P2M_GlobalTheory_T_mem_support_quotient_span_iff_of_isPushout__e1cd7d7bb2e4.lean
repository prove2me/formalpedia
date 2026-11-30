-- Prove2me | solution 1 for P2M_GlobalTheory_T_mem_support_quotient_span_iff_of_isPushout__e1cd7d7bb2e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:34.08426+00:00
-- url     : https://prove2.me/submissions/21b51337-3119-4280-a81b-649caca1ba1a

import Mathlib
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushout
import Mathlib
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
import Theorems.hex_a2.hex_47.Thm_GlobalTheory_SupportBC_mem_support_quotient_span_iff_of_isPushout


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S R' S' : CommRingCat.{0}) (qa : R ⟶ S) (ba : R ⟶ R') (ga : S ⟶ S') (qa' : R' ⟶ S'), IsPushout qa ba ga qa' → qa.hom.Finite → ∀ {ι : Type} (s : ι → S) (p : PrimeSpectrum R'), ((letI := qa'.hom.toAlgebra; p ∈ Module.support R' (S' ⧸ Submodule.span R' (Set.range (fun i => ga.hom (s i))))) ↔ (letI := qa.hom.toAlgebra; PrimeSpectrum.comap ba.hom p ∈ Module.support R (S ⧸ Submodule.span R (Set.range s)))) := by
  first | (exact @GlobalTheory.SupportBC.mem_support_quotient_span_iff_of_isPushout) | (exact GlobalTheory.SupportBC.mem_support_quotient_span_iff_of_isPushout) | (intros; apply GlobalTheory.SupportBC.mem_support_quotient_span_iff_of_isPushout  <;> assumption)
end _root_.GlobalTheory.T
