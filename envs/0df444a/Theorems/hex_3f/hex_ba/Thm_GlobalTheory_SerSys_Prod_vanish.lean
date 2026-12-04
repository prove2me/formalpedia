-- Prove2me | Theorems.hex_3f.hex_ba.Thm_GlobalTheory_SerSys_Prod_vanish
-- name    : GlobalTheory.SerSys.Prod.vanish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:28:00.862748+00:00
-- url     : https://prove2.me/theorems/3fbacef2-f276-5e42-a954-947afbf53dae
-- title:
--   Prod: vanish
-- statement:
--   The Prod construction uses the vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentMulOfMapsToParabolicInduction.lean#L70-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentMulOfMapsToParabolicInduction.lean#L70-L134

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Theorems.hex_63.hex_4d.Thm_GlobalTheory_GLq_Opp_vanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Prod
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}

theorem GlobalTheory.SerSys.Prod.vanish (S : Sys g) {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (Gn g (a + b)) U)
    (F f₁ f₂ : (ZMod g)[X]) (hF : F ≠ f₁ * f₂) (u : U) :
    ρ.asAlgebraHom (eN g finSumFinEquiv * mapDomainAlgHom ℂ ℂ (inA finSumFinEquiv) (S.e a f₁) *
      mapDomainAlgHom ℂ ℂ (inB finSumFinEquiv) (S.e b f₂) * S.e (a + b) F) u = 0 := by sorry
