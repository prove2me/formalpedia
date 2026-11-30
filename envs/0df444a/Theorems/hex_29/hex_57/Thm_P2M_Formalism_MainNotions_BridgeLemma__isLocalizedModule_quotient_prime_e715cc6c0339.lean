-- Prove2me | Theorems.hex_29.hex_57.Thm_P2M_Formalism_MainNotions_BridgeLemma__isLocalizedModule_quotient_prime_e715cc6c0339
-- name    : P2M_Formalism_MainNotions_BridgeLemma__isLocalizedModule_quotient_prime_e715cc6c0339
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:00:16.584339+00:00
-- url     : https://prove2.me/theorems/29577669-6b6a-5a48-a25f-bdf28b79a536
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  is Localized Module quotient prime e715cc6c0339: P2 M Formalism Main Notions Bridge Lemma  is Localized Module quotient prime e715cc6c0339
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  is Localized Module quotient prime e715cc6c0339 construction uses the P2 M Formalism Main Notions Bridge Lemma  is Localized Module quotient prime e715cc6c0339 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L34-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L34-L67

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
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_MainNotions_BridgeLemma__isLocalizedModule_quotient_prime_e715cc6c0339 {P : Ideal (𝓞 E)} (hP : P.IsMaximal) {t : 𝓞 E} (ht : t ∈ P) (ht2 : t ∉ P ^ 2) :
    haveI := hP.isPrime
    IsLocalizedModule P.primeCompl (quotientSpanToQuotientPrime P t ht) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«isLocalizedModule_quotient_prime» := P2M_Formalism_MainNotions_BridgeLemma__isLocalizedModule_quotient_prime_e715cc6c0339
