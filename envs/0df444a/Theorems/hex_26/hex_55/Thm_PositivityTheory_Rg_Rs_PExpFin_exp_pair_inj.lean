-- Prove2me | Theorems.hex_26.hex_55.Thm_PositivityTheory_Rg_Rs_PExpFin_exp_pair_inj
-- name    : PositivityTheory.Rg.Rs.PExpFin.exp_pair_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:59.724451+00:00
-- url     : https://prove2.me/theorems/26558fe3-5cea-5467-9590-7f62728aa270
-- title:
--   PExp Fin: exp pair inj
-- statement:
--   The PExp Fin construction uses the exp pair inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PExpFin.lean#L239-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PExpFin.lean#L239-L252

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Definitions.hex_68.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterion
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PExpFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.PExpFin.exp_pair_inj {c c' : ℂ} (h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = Complex.exp (c' * ((1 : ℝ) : ℂ)))
    (h2 : Complex.exp (c * ((√2 : ℝ) : ℂ)) = Complex.exp (c' * ((√2 : ℝ) : ℂ))) : c = c' := by sorry
