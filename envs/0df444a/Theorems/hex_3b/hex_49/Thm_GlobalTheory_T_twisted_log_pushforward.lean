-- Prove2me | Theorems.hex_3b.hex_49.Thm_GlobalTheory_T_twisted_log_pushforward
-- name    : GlobalTheory.T.twisted_log_pushforward
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:22:15.647684+00:00
-- url     : https://prove2.me/theorems/3b4981d3-3e1d-580e-b330-a17f1150c864
-- title:
--   T: twisted log pushforward
-- statement:
--   The T construction uses the twisted log pushforward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedLogPushforwardStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedLogPushforwardStatement.lean#L7-L8

import Mathlib
import Definitions.hex_98.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLogPushforward
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLogPushforwardStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_log_pushforward : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) (T : Tw Z), T.LnPush := by sorry
