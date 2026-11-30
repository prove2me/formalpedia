-- Prove2me | Theorems.hex_05.hex_b7.Thm_Formalism_L2_Pj_FundamentalDomainD5_h_smul_left
-- name    : Formalism.L2.Pj.FundamentalDomainD5.h_smul_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:48:27.653573+00:00
-- url     : https://prove2.me/theorems/05b7abc5-2375-4410-b4a8-6e233c94c0ab
-- title:
--   Fundamental Domain D5: h smul left
-- statement:
--   The Fundamental Domain D5 construction uses the h smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/HQsmulRight.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/HQsmulRight.lean#L73-L76

import Definitions.hex_b4.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_RhoDotSelf
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_9a.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_HQsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FundamentalDomainD5
open NumberField Matrix ComplexConjugate ReciprocityTheory.MultiplicativeHeights
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {r : ℕ}
variable (S : HermForm K r)

theorem Formalism.L2.Pj.FundamentalDomainD5.h_smul_left (c : K) (x y : Fin r → K) : S.h (c • x) y = S.c c * S.h x y := by sorry
