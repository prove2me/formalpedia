-- Prove2me | Theorems.hex_3b.hex_e8.Thm_P2M_Formalism_L2_Pj_isSec_congr__63b976937f6e
-- name    : P2M_Formalism_L2_Pj_isSec_congr__63b976937f6e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:56:33.875501+00:00
-- url     : https://prove2.me/theorems/3be80fcd-f303-56c8-830f-eb1128cd7916
-- title:
--   P2 M Formalism L2 Pj is Sec congr  63b976937f6e: P2 M Formalism L2 Pj is Sec congr  63b976937f6e
-- statement:
--   The P2 M Formalism L2 Pj is Sec congr  63b976937f6e construction uses the P2 M Formalism L2 Pj is Sec congr  63b976937f6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L251-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ZeroWeightAlgebraicPart.lean#L251-L256

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {T : Top D}

theorem P2M_Formalism_L2_Pj_isSec_congr__63b976937f6e {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {la : Wt X.Ψ r}
    {P Q : Frame X.Ψ r → ℂ} (hPQ : ∀ x ∈ X.dom, P x = Q x) (hP : X.IsSec la P) : X.IsSec la Q := by sorry

alias «Formalism».«L2».«Pj».«isSec_congr'» := P2M_Formalism_L2_Pj_isSec_congr__63b976937f6e
