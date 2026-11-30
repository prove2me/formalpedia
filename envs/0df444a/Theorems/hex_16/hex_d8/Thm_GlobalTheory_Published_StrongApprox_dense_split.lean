-- Prove2me | Theorems.hex_16.hex_d8.Thm_GlobalTheory_Published_StrongApprox_dense_split
-- name    : GlobalTheory.Published.StrongApprox.dense_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:37.92914+00:00
-- url     : https://prove2.me/theorems/16d84501-c000-58b2-8f03-56769f7a31e8
-- title:
--   Strong Approx: dense split
-- statement:
--   The Strong Approx construction uses the dense split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L237-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L237-L254

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Published.StrongApprox.dense_split (H : StrongApproxSU) (D : D7) (V : HSp D) (hV : 2 ≤ V.rank) (e : AE D) (he : IsSplitIdem D e)
    (g : GA D V) (hg : (Formalism.L2.Theta.mt V g).det = 1) :
    g ∈ closure {x : GA D V | ∃ γ ∈ GQ V, (Formalism.L2.Theta.mt V γ).det = 1 ∧
      ∃ h : GA D V, SuppAt e V h ∧ (Formalism.L2.Theta.mt V h).det = 1 ∧ x = γ * h} := by sorry
