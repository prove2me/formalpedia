-- Prove2me | Theorems.hex_0e.hex_5e.Thm_Formalism_MainNotions_Inhab_tie_TTwVals_of_mem
-- name    : Formalism.MainNotions.Inhab.tie_TTwVals_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:37.271403+00:00
-- url     : https://prove2.me/theorems/0e5e11e7-baef-5c47-b980-e04b6951f112
-- title:
--   Inhab: tie TTw Vals of mem
-- statement:
--   The Inhab construction uses the tie TTw Vals of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L297-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L297-L308

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)

theorem Formalism.MainNotions.Inhab.tie_TTwVals_of_mem (p : ℕ) (w0 : D.what₂.places.Pl)
    (h0 : w0 ∈ suppAt (tieWeightData L0 X0 K dr len hw hg hu) p) :
    TTwVals (tieWeightData L0 X0 K dr len hw hg hu) p = {(G.TTP X0 K (G.aL L0) (G.bL L0) p).image Formalism.HC.Frame.A.val} := by sorry
