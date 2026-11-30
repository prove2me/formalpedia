-- Prove2me | Theorems.hex_39.hex_54.Thm_GlobalTheory_Mem_span_image_eq_coeSubmodule_map
-- name    : GlobalTheory.Mem.span_image_eq_coeSubmodule_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:33:24.249964+00:00
-- url     : https://prove2.me/theorems/3954a31a-9aba-51cd-b2ac-a81ffd534b43
-- title:
--   Mem: span image eq coe Submodule map
-- statement:
--   The Mem construction uses the span image eq coe Submodule map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetTypeNormPrincipal.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetTypeNormPrincipal.lean#L10-L21

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.span_image_eq_coeSubmodule_map {E K : Type} [Field E] [Field K] [NumberField K]
    (f : E →+* K) (𝔞 : Ideal (𝓞 E)) :
    Submodule.span (𝓞 K) {x : K | ∃ a ∈ 𝔞, x = f (a : E)} =
      IsLocalization.coeSubmodule K (𝔞.map (RingOfIntegers.mapRingHom f)) := by sorry
