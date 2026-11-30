-- Prove2me | Theorems.hex_16.hex_e9.Thm_GlobalTheory_CNorm_tensor_repr_map
-- name    : GlobalTheory.CNorm.tensor_repr_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:35.652609+00:00
-- url     : https://prove2.me/theorems/16e9e22b-f2ae-572c-ab25-578614672285
-- title:
--   CNorm: tensor repr map
-- statement:
--   The CNorm construction uses the tensor repr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeBaseChangeProperties.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNormFromBaseChangeBaseChangeProperties.lean#L11-L20

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_ad.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNormFromBaseChangeBaseChangeProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CNorm.tensor_repr_map {ι : Type} (b : Module.Basis ι F E) {K K' : Type} [CommRing K] [Algebra F K]
    [CommRing K'] [Algebra F K'] (φ : K →ₐ[F] K') (y : K ⊗[F] E) (i : ι) :
    (Algebra.TensorProduct.basis K' b).repr (Algebra.TensorProduct.map φ (AlgHom.id F E) y) i =
      φ ((Algebra.TensorProduct.basis K b).repr y i) := by sorry
