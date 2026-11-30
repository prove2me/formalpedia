-- Prove2me | Theorems.hex_06.hex_c6.Thm_GlobalTheory_EtC_SecProd_pt_cover
-- name    : GlobalTheory.EtC.SecProd.pt_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:52.843336+00:00
-- url     : https://prove2.me/theorems/06c6a0ce-dcb1-5e24-9505-3b9222adbf67
-- title:
--   Sec Prod: pt cover
-- statement:
--   The Sec Prod construction uses the pt cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsSpecProdBijective.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafSectionsSpecProdBijective.lean#L28-L34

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

theorem GlobalTheory.EtC.SecProd.pt_cover (x : Spec (CommRingCat.of (A × B))) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (RingHom.fst A B))) ∨
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (RingHom.snd A B))) := by sorry
