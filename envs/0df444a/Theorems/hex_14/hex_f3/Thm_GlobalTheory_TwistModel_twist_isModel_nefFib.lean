-- Prove2me | Theorems.hex_14.hex_f3.Thm_GlobalTheory_TwistModel_twist_isModel_nefFib
-- name    : GlobalTheory.TwistModel.twist_isModel_nefFib
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:57:50.802887+00:00
-- url     : https://prove2.me/theorems/14f3b140-05b7-5e5a-bc91-efa01d178477
-- title:
--   Twist Model: twist is Model nef Fib
-- statement:
--   The Twist Model construction uses the twist is Model nef Fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistIsModelNefFib.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistIsModelNefFib.lean#L38-L47

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCompAlgebraMap
import Definitions.hex_a0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistIsModelNefFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TwistModel

theorem GlobalTheory.TwistModel.twist_isModel_nefFib : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (ci : InfinitePlace F → ℝ) (cf : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support cf).Finite → (A.IsModel → (A.twist ci cf).IsModel) ∧ (A.NefFib → (A.twist ci cf).NefFib) := by sorry
