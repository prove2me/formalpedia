-- Prove2me | Theorems.hex_34.hex_53.Thm_GlobalTheory_SelfDualFrame_mem_intV_iff
-- name    : GlobalTheory.SelfDualFrame.mem_intV_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:47.948958+00:00
-- url     : https://prove2.me/theorems/34536633-8c3b-5c63-91a8-3dbe91c8984f
-- title:
--   Self Dual Frame: mem int V iff
-- statement:
--   The Self Dual Frame construction uses the mem int V iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsFrameCm.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsFrameCm.lean#L26-L45

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsFrameCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelfDualFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
open GlobalTheory.SelfDualGenus
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))

theorem GlobalTheory.SelfDualFrame.mem_intV_iff (z : E ⊗[maximalRealSubfield E] v.adicCompletion (maximalRealSubfield E)) :
    z ∈ intV E v ↔ sw v z ∈ locOrder v := by sorry
