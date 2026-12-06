-- Prove2me | Theorems.hex_27.hex_15.Thm_GlobalTheory_BCT_OrbProd_fun_inv
-- name    : GlobalTheory.BCT.OrbProd.fun_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:55.818585+00:00
-- url     : https://prove2.me/theorems/2715445f-d8c8-585d-aec6-8ca2de9c0434
-- title:
--   Orb Prod: fun inv
-- statement:
--   The Orb Prod construction uses the fun inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L199-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L199-L208

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbProd
variable {G : Type} [Group G]

theorem GlobalTheory.BCT.OrbProd.fun_inv (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ) {t k : G} (ht : t ∈ twCent θ δ)
    (hk : k ∈ K) (x : G) :
    (fun k1 : K => f ((t * x * k * k1)⁻¹ * δ * θ (t * x * k * k1))) =
      fun k1 : K => (fun k2 : K => f ((x * k2)⁻¹ * δ * θ (x * k2))) (⟨k, hk⟩ * k1) := by sorry
