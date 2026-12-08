-- Prove2me | Theorems.hex_3c.hex_5b.Thm_GlobalTheory_SchwartzAInt_integrable_of_mem
-- name    : GlobalTheory.SchwartzAInt.integrable_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:02:24.772498+00:00
-- url     : https://prove2.me/theorems/3c5b05dc-7f86-5ee5-ad83-e045a0a9711a
-- title:
--   Schwartz AInt: integrable of mem
-- statement:
--   The Schwartz AInt construction uses the integrable of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMem.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMem.lean#L45-L55

import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnisoClauseOfFirstTerm
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartz
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SchwartzAInt
open GlobalTheory.RegSch.IkSchwartz GlobalTheory.PartialIntegral

theorem GlobalTheory.SchwartzAInt.integrable_of_mem : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (m n : ℕ) (μ : Measure (Mx D m n)) (𝓕 : Set (Mx D m n)),
    IsCovolOne (ratMx D m n) μ 𝓕 → ∀ Φ ∈ schwartzA θ m n, Integrable Φ μ := by sorry
