-- Prove2me | Theorems.hex_05.hex_91.Thm_GlobalTheory_TruncKer_WittFrame_IsGood_isCompact
-- name    : GlobalTheory.TruncKer.WittFrame.IsGood.isCompact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:27:58.42061+00:00
-- url     : https://prove2.me/theorems/05911eb9-3bd5-58f3-8936-1dbc946908ac
-- title:
--   Is Good: is Compact
-- statement:
--   The Is Good construction uses the is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L365-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L365-L369

import Mathlib
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LinearIndependentE
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletion
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MulMemRiemannRochSpaceAdd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct NNReal Classical
open GlobalTheory GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {Φ : WittFrame V} {K : Subgroup (GA D V)}

theorem GlobalTheory.TruncKer.WittFrame.IsGood.isCompact {L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    {a : GL (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E)} (h : Φ.IsGood D.sp.cm L a) :
    IsCompact (levelAll D.sp.cm.sig V.gram L a : Set (GA D V)) := by sorry
