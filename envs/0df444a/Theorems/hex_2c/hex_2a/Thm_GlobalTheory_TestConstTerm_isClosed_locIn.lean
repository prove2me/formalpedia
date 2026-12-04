-- Prove2me | Theorems.hex_2c.hex_2a.Thm_GlobalTheory_TestConstTerm_isClosed_locIn
-- name    : GlobalTheory.TestConstTerm.isClosed_locIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:46:58.952815+00:00
-- url     : https://prove2.me/theorems/2c2aa261-b0ab-5507-89d8-05464993e913
-- title:
--   Test Const Term: is Closed loc In
-- statement:
--   The Test Const Term construction uses the is Closed loc In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentIntegralsPureTensorVanishOfLocal.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentIntegralsPureTensorVanishOfLocal.lean#L64-L68

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_7a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZeroStatement
import Definitions.hex_72.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentIntegralsPureTensorVanishOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TestConstTerm
variable {D : D7} {V : HSp D} (𝔉 : IsoFlag V) (v : HeightOneSpectrum (𝓞 D.host.F))

theorem GlobalTheory.TestConstTerm.isClosed_locIn : IsClosed (locIn 𝔉 v : Set (NA 𝔉)) := by sorry
