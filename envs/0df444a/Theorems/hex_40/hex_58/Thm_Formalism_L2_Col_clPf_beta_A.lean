-- Prove2me | Theorems.hex_40.hex_58.Thm_Formalism_L2_Col_clPf_beta_A
-- name    : Formalism.L2.Col.clPf_beta_A
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:37.726395+00:00
-- url     : https://prove2.me/theorems/40584f3f-2171-5a0b-92ae-6eedcbd55b11
-- title:
--   Col: cl Pf beta A
-- statement:
--   The Col construction uses the cl Pf beta A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L28-L44

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_beta_A (hr : k₀ + rS < r) (ht : 0 < t) {A J : ℕ} (hA : A = r + J * t) {p p' : ℕ} (hp' : p' < A)
    (h : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t p') : p < A := by sorry
