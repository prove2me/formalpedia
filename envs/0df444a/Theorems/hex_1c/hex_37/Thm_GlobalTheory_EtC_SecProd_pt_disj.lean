-- Prove2me | Theorems.hex_1c.hex_37.Thm_GlobalTheory_EtC_SecProd_pt_disj
-- name    : GlobalTheory.EtC.SecProd.pt_disj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:38.014231+00:00
-- url     : https://prove2.me/theorems/1c373ec9-b8bc-5110-9768-d287a5c14dd1
-- title:
--   Sec Prod: pt disj
-- statement:
--   The Sec Prod construction uses the pt disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsSpecProdBijective.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsSpecProdBijective.lean#L36-L40

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_c4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSpecProdBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SecProd
variable (A B : Type) [CommRing A] [CommRing B]

theorem GlobalTheory.EtC.SecProd.pt_disj (y : Spec (CommRingCat.of A)) (z : Spec (CommRingCat.of B)) :
    (Spec.map (CommRingCat.ofHom (RingHom.fst A B))) y ≠ (Spec.map (CommRingCat.ofHom (RingHom.snd A B))) z := by sorry
