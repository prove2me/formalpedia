-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:34:37.366971+00:00
-- url     : https://prove2.me/submissions/4d72f8a5-f425-48a4-bd66-31acea162b90

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_3d.hex_83.Thm_GlobalTheory_CMPrimeIdele_exists_single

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
variable (hΦ : Comp Φ)
include hΦ
namespace GlobalTheory.CMPrimeIdele
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : ∃ e, IsDelta Φ P e := by
  obtain ⟨α, h1, h0⟩ := exists_single E P
  obtain ⟨z, h2, rfl⟩ := hΦ.2.1 α
  exact ⟨z, h2, h1, h0⟩
end GlobalTheory.CMPrimeIdele
