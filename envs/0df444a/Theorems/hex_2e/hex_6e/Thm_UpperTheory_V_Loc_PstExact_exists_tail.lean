-- Prove2me | Theorems.hex_2e.hex_6e.Thm_UpperTheory_V_Loc_PstExact_exists_tail
-- name    : UpperTheory.V.Loc.PstExact.exists_tail
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:12:34.868491+00:00
-- url     : https://prove2.me/theorems/2e6e9351-f997-5ffd-bced-28cbab6c9e93
-- title:
--   Pst Exact: exists tail
-- statement:
--   The Pst Exact construction uses the exists tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PstExact.lean#L194-L205

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}

theorem UpperTheory.V.Loc.PstExact.exists_tail (r : Γ →* GL (Fin (n + 1)) k) (hr : ∀ g i j, j < i → (r g).val i j = 0) :
    ∃ r' : Γ →* GL (Fin n) k, ∀ g (i j : Fin n), (r' g).val i j = (r g).val i.succ j.succ := by sorry
