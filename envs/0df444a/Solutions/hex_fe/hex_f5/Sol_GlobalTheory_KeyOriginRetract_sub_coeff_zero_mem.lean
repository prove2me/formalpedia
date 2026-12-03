-- Prove2me | solution 1 for GlobalTheory.KeyOriginRetract.sub_coeff_zero_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:13:40.738318+00:00
-- url     : https://prove2.me/submissions/8cadd92e-c723-4680-9c50-a300692a5c2d

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_24.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittingDatumBaseChangeLocalEnlargementStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingModTEmbedsStrictHenselianStatement
import Definitions.hex_9d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnlargeStrictHenselisationRetractMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginRetract
namespace GlobalTheory.KeyOriginRetract
theorem _root_.solution {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra (Polynomial R) B]
    [IsScalarTower R (Polynomial R) B] (p : Polynomial R) :
    algebraMap (Polynomial R) B p - algebraMap R B (p.coeff 0) ∈
      Ideal.span {algebraMap (Polynomial R) B Polynomial.X} := by
  obtain ⟨r, hr⟩ := (Polynomial.X_dvd_sub_C (p := p))
  rw [IsScalarTower.algebraMap_apply R (Polynomial R) B, Polynomial.algebraMap_eq, ← map_sub, hr, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end GlobalTheory.KeyOriginRetract
