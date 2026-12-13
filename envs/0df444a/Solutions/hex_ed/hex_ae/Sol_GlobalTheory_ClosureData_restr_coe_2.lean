-- Prove2me | solution 2 for GlobalTheory.ClosureData.restr_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:00:51.817486+00:00
-- url     : https://prove2.me/submissions/fafe52ee-52d0-424b-938e-74b4e46b264c

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveTraceGaloisData
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureOverGenericFibreHartogsStatement
import Definitions.hex_11.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMemIntegralClosureOverGenericFibreStatement
import Definitions.hex_fc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureZmodTorsorGenericFibreData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ClosureData
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth
variable {A R D : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing D]
  [Algebra (GenFib A R) D]
theorem solution (σ : D ≃ₐ[GenFib A R] D) (c : closure A R D) :
    ((letI := closureAlg A R D; restr σ c : closure A R D) : D) = σ c := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
