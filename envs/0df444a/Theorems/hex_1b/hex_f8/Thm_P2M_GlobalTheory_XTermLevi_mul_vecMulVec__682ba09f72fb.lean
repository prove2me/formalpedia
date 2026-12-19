-- Prove2me | Theorems.hex_1b.hex_f8.Thm_P2M_GlobalTheory_XTermLevi_mul_vecMulVec__682ba09f72fb
-- name    : P2M_GlobalTheory_XTermLevi_mul_vecMulVec__682ba09f72fb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:47:24.444078+00:00
-- url     : https://prove2.me/theorems/1bf88736-5fac-5baa-9ae0-0c793e3f9de7
-- title:
--   P2 M Global Theory XTerm Levi mul vec Mul Vec  682ba09f72fb: P2 M Global Theory XTerm Levi mul vec Mul Vec  682ba09f72fb
-- statement:
--   The P2 M Global Theory XTerm Levi mul vec Mul Vec  682ba09f72fb construction uses the P2 M Global Theory XTerm Levi mul vec Mul Vec  682ba09f72fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBSecond.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBSecond.lean#L48-L53

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescent
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_2c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermComplement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleAdaptedRestrictionStatement
import Definitions.hex_13.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBSecond
import Theorems.hex_c9.hex_92.Thm_P2M_GlobalTheory_DoubledPlaneEmb_mul_vecMulVec__e03458c67f6e
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.XTermLevi

theorem P2M_GlobalTheory_XTermLevi_mul_vecMulVec__682ba09f72fb {R : Type} [CommRing R] {n d : ℕ} (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (y : Fin d → R) :
    A * Matrix.vecMulVec x y = Matrix.vecMulVec (A *ᵥ x) y := by sorry

alias «GlobalTheory».«XTermLevi».«mul_vecMulVec'» := P2M_GlobalTheory_XTermLevi_mul_vecMulVec__682ba09f72fb
