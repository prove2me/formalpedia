-- Prove2me | Theorems.hex_15.hex_37.Thm_P2M_GlobalTheory_IsoPhaseVal_hA_smul_right__ca6fb4affa94
-- name    : P2M_GlobalTheory_IsoPhaseVal_hA_smul_right__ca6fb4affa94
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:39:28.180136+00:00
-- url     : https://prove2.me/theorems/15371603-4556-5bca-9028-c89102f3dec5
-- title:
--   P2 M Global Theory Iso Phase Val h A smul right  ca6fb4affa94: P2 M Global Theory Iso Phase Val h A smul right  ca6fb4affa94
-- statement:
--   The P2 M Global Theory Iso Phase Val h A smul right  ca6fb4affa94 construction uses the P2 M Global Theory Iso Phase Val h A smul right  ca6fb4affa94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormula.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormula.lean#L27-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_78.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormula
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
noncomputable section
open GlobalTheory GlobalTheory.IsoPhaseVal
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_IsoPhaseVal_hA_smul_right__ca6fb4affa94 (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v w : Fin n → AE F E) (β : AE F E) :
    hA σ J v (β • w) = cA σ β * hA σ J v w := by sorry

alias «GlobalTheory».«IsoPhaseVal».«hA_smul_right'» := P2M_GlobalTheory_IsoPhaseVal_hA_smul_right__ca6fb4affa94
