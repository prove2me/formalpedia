-- Prove2me | Theorems.hex_41.hex_d7.Thm_GlobalTheory_ThK_Unfold_countable_ratU
-- name    : GlobalTheory.ThK.Unfold.countable_ratU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:10:39.848232+00:00
-- url     : https://prove2.me/theorems/41d7f0f4-c25c-56ff-83ff-bb602d385149
-- title:
--   Unfold: countable rat U
-- statement:
--   The Unfold construction uses the countable rat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenThetaTriples.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEigenThetaTriples.lean#L24-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCosetParametrizationStatement
import Definitions.hex_4a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleFirstStatement
import Definitions.hex_c8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleSecondStatement
import Definitions.hex_aa.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCosetRepresentativesStatement
import Definitions.hex_8b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenThetaTriples
import Theorems.hex_3d.hex_87.Thm_GlobalTheory_QDom_countable_ratU
import Theorems.hex_27.hex_6b.Thm_GlobalTheory_UnipCT_countable_ratU
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Unfold

theorem GlobalTheory.ThK.Unfold.countable_ratU {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Countable (ratU σ J) := by sorry
