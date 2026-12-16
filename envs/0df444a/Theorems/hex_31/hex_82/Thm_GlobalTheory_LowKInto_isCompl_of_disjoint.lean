-- Prove2me | Theorems.hex_31.hex_82.Thm_GlobalTheory_LowKInto_isCompl_of_disjoint
-- name    : GlobalTheory.LowKInto.isCompl_of_disjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:19:06.268428+00:00
-- url     : https://prove2.me/theorems/31825f7b-9948-5d63-8a41-5fcd80c2d642
-- title:
--   Low KInto: is Compl of disjoint
-- statement:
--   The Low KInto construction uses the is Compl of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowPartPreservedByEquivariant.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowPartPreservedByEquivariant.lean#L23-L42

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_87.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialTripleProductStatement
import Definitions.hex_9e.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedKStableFiniteExtensionStatement
import Definitions.hex_94.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLowPartKEquivariantStatement
import Definitions.hex_61.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartPreservedByEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LowKInto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LowKInto.isCompl_of_disjoint {P : Type} [AddCommGroup P] [Module ℂ P] (V N C : Submodule ℂ P) (hVN : V ⊓ N = ⊥)
    (hC : IsCompl (V ⊔ N) C) : IsCompl N (V ⊔ C) := by sorry
