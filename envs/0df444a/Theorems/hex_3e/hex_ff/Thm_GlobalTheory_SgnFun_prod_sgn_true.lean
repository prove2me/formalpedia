-- Prove2me | Theorems.hex_3e.hex_ff.Thm_GlobalTheory_SgnFun_prod_sgn_true
-- name    : GlobalTheory.SgnFun.prod_sgn_true
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:54:11.365008+00:00
-- url     : https://prove2.me/theorems/3eff1a66-169c-5ed4-8bd7-1b7f350b1a1a
-- title:
--   Sgn Fun: prod sgn true
-- statement:
--   The Sgn Fun construction uses the prod sgn true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean#L81-L87

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}

theorem GlobalTheory.SgnFun.prod_sgn_true (hL : SgnLaw θ true V) {k : ℕ} (τs : Fin k → D.what₂.Tau)
    (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ) (g : GA D (sgn true V)) (t : Fin k → ℝ) :
    ofSgn true V (g * (List.ofFn fun i => oneP θ (sgn true V) (τs i) (Xs i) (t i)).prod) =
      ofSgn true V g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod := by sorry
