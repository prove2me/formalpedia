-- Prove2me | Theorems.hex_2e.hex_63.Thm_P2M_Formalism_MainNotions_BridgeLemma__loss_nonneg__12bda542bfcc
-- name    : P2M_Formalism_MainNotions_BridgeLemma__loss_nonneg__12bda542bfcc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:59:51.524265+00:00
-- url     : https://prove2.me/theorems/2e63ef07-0ed1-5dea-ad1e-d197d4caa160
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  loss nonneg  12bda542bfcc: P2 M Formalism Main Notions Bridge Lemma  loss nonneg  12bda542bfcc
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  loss nonneg  12bda542bfcc construction uses the P2 M Formalism Main Notions Bridge Lemma  loss nonneg  12bda542bfcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L415-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L415-L420

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__loss_nonneg__12bda542bfcc {b : ℝ} (hb : 0 ≤ b) (C : ℝ) (m : ℕ) {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)
    (γ : MatKR k r) (p : Point ℂ (r + 1)) : 0 ≤ lossP b C m z z' γ p := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«loss_nonneg₂» := P2M_Formalism_MainNotions_BridgeLemma__loss_nonneg__12bda542bfcc
