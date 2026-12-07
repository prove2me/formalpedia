-- Prove2me | Theorems.hex_33.hex_4c.Thm_GlobalTheory_ThK_ConeEuler_StabComp_idem_mulVec_mem
-- name    : GlobalTheory.ThK.ConeEuler.StabComp.idem_mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:45.758245+00:00
-- url     : https://prove2.me/theorems/334c5f9c-e528-574a-9069-94877852780c
-- title:
--   Stab Comp: idem mul Vec mem
-- statement:
--   The Stab Comp construction uses the idem mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompMemOfIsStab.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompMemOfIsStab.lean#L48-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.ConeEuler.StabComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeEuler.StabComp.idem_mulVec_mem {n : ℕ} {X : Spc F E n} {ε : AF F} (hε : ∀ v, evFin F v ε ∈ v.adicCompletionIntegers F)
    {G : Matrix (Fin n) (Fin n) (AE F E)} {z : Fin n → AE F E} (hz : z ∈ latHat X) (hG : G *ᵥ z ∈ latHat X) :
    (ε • G + (1 - ε) • (1 : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ z ∈ latHat X := by sorry
