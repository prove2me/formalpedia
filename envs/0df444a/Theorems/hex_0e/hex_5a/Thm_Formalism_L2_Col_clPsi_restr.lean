-- Prove2me | Theorems.hex_0e.hex_5a.Thm_Formalism_L2_Col_clPsi_restr
-- name    : Formalism.L2.Col.clPsi_restr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:37:52.093126+00:00
-- url     : https://prove2.me/theorems/0e5a1e3f-e94b-5881-9938-8720636073cf
-- title:
--   Col: cl Psi restr
-- statement:
--   The Col construction uses the cl Psi restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPsi.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPsi.lean#L17-L24

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.clPsi_restr {n c : ℕ} (κ : Sp E n ≃ₗ[E] Sp E n) (v : Sp E (n + c)) :
    LinearMap.funLeft E E (Fin.castAdd c) (clL_ext c κ v) = κ (LinearMap.funLeft E E (Fin.castAdd c) v) := by sorry
