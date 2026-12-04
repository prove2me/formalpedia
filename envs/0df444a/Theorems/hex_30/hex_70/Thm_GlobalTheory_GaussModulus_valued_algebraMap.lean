-- Prove2me | Theorems.hex_30.hex_70.Thm_GlobalTheory_GaussModulus_valued_algebraMap
-- name    : GlobalTheory.GaussModulus.valued_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:26:32.608483+00:00
-- url     : https://prove2.me/theorems/3070437f-0168-52b9-8b76-568d07adea65
-- title:
--   Gauss Modulus: valued algebra Map
-- statement:
--   The Gauss Modulus construction uses the valued algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocKCongr.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocKCongr.lean#L13-L15

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKCongr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (atFin unif IsUnitAt)
open GlobalTheory GlobalTheory.GaussModulus
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.GaussModulus.valued_algebraMap (w : HeightOneSpectrum (𝓞 E)) (z : E) :
    Valued.v (algebraMap E (w.adicCompletion E) z) = w.valuation E z := by sorry
