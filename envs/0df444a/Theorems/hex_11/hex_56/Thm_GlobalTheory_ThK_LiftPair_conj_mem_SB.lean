-- Prove2me | Theorems.hex_11.hex_56.Thm_GlobalTheory_ThK_LiftPair_conj_mem_SB
-- name    : GlobalTheory.ThK.LiftPair.conj_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:44:36.100202+00:00
-- url     : https://prove2.me/theorems/11565116-6ac7-5168-a78c-460a3dbe6b55
-- title:
--   Lift Pair: conj mem SB
-- statement:
--   The Lift Pair construction uses the conj mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensSmul.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensSmul.lean#L25-L27

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_e2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkewStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomainStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensorsStatement
import Definitions.hex_19.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticWeilActionStatement
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensSmul
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_DblEval_ConjLoc_conj_mem_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftPair
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] GlobalTheory.ThK.LiftPair.locFieldLP'

theorem GlobalTheory.ThK.LiftPair.conj_mem_SB {X : Type} [TopologicalSpace X] {Ψ : X → ℂ} (hΨ : Ψ ∈ GlobalTheory.SplitWeil.SB X) :
    (fun x => (starRingEnd ℂ) (Ψ x)) ∈ GlobalTheory.SplitWeil.SB X := by sorry
