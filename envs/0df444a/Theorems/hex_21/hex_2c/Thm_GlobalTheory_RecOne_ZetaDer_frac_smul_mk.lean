-- Prove2me | Theorems.hex_21.hex_2c.Thm_GlobalTheory_RecOne_ZetaDer_frac_smul_mk
-- name    : GlobalTheory.RecOne.ZetaDer.frac_smul_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:23:00.622632+00:00
-- url     : https://prove2.me/theorems/212cd286-cec3-53c7-8a3d-2f4b7394ae2d
-- title:
--   Zeta Der: frac smul mk
-- statement:
--   The Zeta Der construction uses the frac smul mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsZetaDerivationInertiaCyclotomicAlgebra.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsZetaDerivationInertiaCyclotomicAlgebra.lean#L56-L58

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_0d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosure
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicDvdOfAevalPrimitiveRootInertiaFixedStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsZetaDerivationInertiaCyclotomicAlgebra
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_5e.hex_b3.Thm_GlobalTheory_AlmostEt_frac_smul_mk
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
noncomputable section
open GlobalTheory GlobalTheory.RecOne GlobalTheory.RecOne.ZetaDer
open Polynomial
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.RecOne.ZetaDer.frac_smul_mk {A : ValuationSubring Ω} (s : A) (x : Ω) :
    s • (Submodule.Quotient.mk x : FracA A) = Submodule.Quotient.mk ((s : Ω) * x) := by sorry
