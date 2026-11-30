-- Prove2me | Theorems.hex_19.hex_92.Thm_GlobalTheory_TamOne_locCount_one_eq_resOrder
-- name    : GlobalTheory.TamOne.locCount_one_eq_resOrder
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:24:10.724031+00:00
-- url     : https://prove2.me/theorems/199280ce-4fc3-5c51-b8dd-634289ab8160
-- title:
--   Tam One: loc Count one eq res Order
-- statement:
--   The Tam One construction uses the loc Count one eq res Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCountOneEqResidueOrder.lean#L24-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCountOneEqResidueOrder.lean#L24-L83

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_a8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotientStatement
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTransposeStatement
import Definitions.hex_24.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIffStatement
import Definitions.hex_51.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjectionStatement
import Definitions.hex_5e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdealStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalTraceOneElementStatement
import Definitions.hex_9f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrixStatement
import Definitions.hex_2b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSpecialUnitarySplitEqSLStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardReductionUnitaryEqSuMatStatement
import Definitions.hex_66.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJStatement
import Definitions.hex_3d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TamOne
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne

theorem GlobalTheory.TamOne.locCount_one_eq_resOrder : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 2 ≤ r → Unr E → SelfDualLat G Λ → ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), locCount (IsCMField.complexConj E).toAlgHom Gᵀ Λ v 1 = resOrder E r v := by sorry
