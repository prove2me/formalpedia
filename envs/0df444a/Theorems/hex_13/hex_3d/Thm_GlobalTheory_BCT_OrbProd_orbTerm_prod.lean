-- Prove2me | Theorems.hex_13.hex_3d.Thm_GlobalTheory_BCT_OrbProd_orbTerm_prod
-- name    : GlobalTheory.BCT.OrbProd.orbTerm_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:44.244483+00:00
-- url     : https://prove2.me/theorems/133df964-fa1d-58bb-893a-318d98b762ac
-- title:
--   Orb Prod: orb Term prod
-- statement:
--   The Orb Prod construction uses the orb Term prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L238-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L238-L251

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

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
variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']

theorem GlobalTheory.BCT.OrbProd.orbTerm_prod (θ : G →* G) (θ' : G' →* G') (K : Subgroup G) (K' : Subgroup G') (δ : G) (δ' : G')
    (f : G → ℂ) (f' : G' → ℂ) (x : G) (x' : G')
    (hf : (rStab fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))).index ≠ 0)
    (hf' : (rStab fun k : K' => f' ((x' * k)⁻¹ * δ' * θ' (x' * k))).index ≠ 0) :
    orbTerm (θ.prodMap θ') (K.prod K') (δ, δ') (fun y => f y.1 * f' y.2) (x, x') =
      orbTerm θ K δ f x * orbTerm θ' K' δ' f' x' := by sorry
