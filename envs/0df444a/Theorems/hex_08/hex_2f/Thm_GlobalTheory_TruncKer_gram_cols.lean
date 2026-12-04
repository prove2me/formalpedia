-- Prove2me | Theorems.hex_08.hex_2f.Thm_GlobalTheory_TruncKer_gram_cols
-- name    : GlobalTheory.TruncKer.gram_cols
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:28:13.892356+00:00
-- url     : https://prove2.me/theorems/082f949b-8f17-52b1-aead-3f354f518116
-- title:
--   Trunc Ker: gram cols
-- statement:
--   The Trunc Ker construction uses the gram cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/MulMemRiemannRochSpaceAdd.lean#L137-L141

import Mathlib
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LinearIndependentE
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletion
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MulMemRiemannRochSpaceAdd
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
  (V : HSpace E)

theorem GlobalTheory.TruncKer.gram_cols {p q : Type} (x : p → V.V) (y : q → V.V) :
    cT (hc.sig : E →+* E) (cols V x) * V.gram * cols V y = of fun i j => V.hT (x i) (y j) := by sorry
