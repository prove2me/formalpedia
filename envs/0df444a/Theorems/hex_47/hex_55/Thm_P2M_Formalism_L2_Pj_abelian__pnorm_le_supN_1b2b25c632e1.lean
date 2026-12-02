-- Prove2me | Theorems.hex_47.hex_55.Thm_P2M_Formalism_L2_Pj_abelian__pnorm_le_supN_1b2b25c632e1
-- name    : P2M_Formalism_L2_Pj_abelian__pnorm_le_supN_1b2b25c632e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:07:31.580573+00:00
-- url     : https://prove2.me/theorems/47559896-de73-5d9f-a0db-05abc260d9bf
-- title:
--   P2 M Formalism L2 Pj abelian  pnorm le sup N 1b2b25c632e1: P2 M Formalism L2 Pj abelian  pnorm le sup N 1b2b25c632e1
-- statement:
--   The P2 M Formalism L2 Pj abelian  pnorm le sup N 1b2b25c632e1 construction uses the P2 M Formalism L2 Pj abelian  pnorm le sup N 1b2b25c632e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkFD.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkFD.lean#L29-L35

import Definitions.hex_fc.hex_c9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_D6P4Statement
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_Formalism_L2_Pj_abelian__pnorm_le_supN_1b2b25c632e1 {Comp : Type} (X : Comp → Data E r) (la : ∀ c, Wt (X c).Ψ r) (P : FDSec X)
    (hfin : supE X la P ≠ ⊤) (c : Comp) (x : Frame (X c).Ψ r) (hx : x ∈ (X c).dom) :
    (X c).pnorm (la c) (P c) x ≤ supN X la P := by sorry

alias «Formalism».«L2».«Pj».«abelian₂».«pnorm_le_supN» := P2M_Formalism_L2_Pj_abelian__pnorm_le_supN_1b2b25c632e1
