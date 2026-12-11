-- Prove2me | Theorems.hex_2f.hex_04.Thm_GlobalTheory_LocM_Cht_CompletedClosure_exists_scf_dense
-- name    : GlobalTheory.LocM.Cht.CompletedClosure.exists_scf_dense
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:00:11.249841+00:00
-- url     : https://prove2.me/theorems/2f040fd2-a3e2-571b-b261-7d26006fc854
-- title:
--   Completed Closure: exists scf dense
-- statement:
--   The Completed Closure construction uses the exists scf dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L94-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L94-L133

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrier
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Cardinal
open Formalism.MainNotions.DIV.Cons (SCF intO BigT)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.CompletedClosure

theorem GlobalTheory.LocM.Cht.CompletedClosure.exists_scf_dense {p : ℕ} {F C : Type} [Field F] [CharZero F] [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [Algebra F C] (hF : #F ≤ 𝔠)
    (hp : ‖(p : C)‖ = (p : ℝ)⁻¹) {x : F} (hx : 1 < ‖algebraMap F C x‖) :
    ∃ (D : SCF p) (i : F →+* ↥D.S), (∀ y, ‖i y‖ = ‖algebraMap F C y‖) ∧
      Dense {z : ↥D.S | ∃ q : Polynomial F, q ≠ 0 ∧ q.eval₂ i z = 0} := by sorry
