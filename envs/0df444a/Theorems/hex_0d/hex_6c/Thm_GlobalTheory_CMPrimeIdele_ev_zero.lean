-- Prove2me | Theorems.hex_0d.hex_6c.Thm_GlobalTheory_CMPrimeIdele_ev_zero
-- name    : GlobalTheory.CMPrimeIdele.ev_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:07:08.380145+00:00
-- url     : https://prove2.me/theorems/0d6c49c5-eaf1-4500-872b-ff81ea89ca6a
-- title:
--   CMPrime Idele: ev zero
-- statement:
--   The CMPrime Idele construction uses the ev zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L222-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsPrimeIdemOfComp.lean#L222-L222

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
variable {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}

theorem GlobalTheory.CMPrimeIdele.ev_zero (Q : HeightOneSpectrum (𝓞 E)) : Φ 0 Q = 0 := by sorry
