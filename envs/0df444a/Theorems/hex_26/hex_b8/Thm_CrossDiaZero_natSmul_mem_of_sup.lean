-- Prove2me | Theorems.hex_26.hex_b8.Thm_CrossDiaZero_natSmul_mem_of_sup
-- name    : CrossDiaZero.natSmul_mem_of_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:36:01.157206+00:00
-- url     : https://prove2.me/theorems/26b82a0e-fc81-5cf5-98fc-4494dbca83d3
-- title:
--   Cross Dia Zero: nat Smul mem of sup
-- statement:
--   The Cross Dia Zero construction uses the nat Smul mem of sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Common.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Common.lean#L17-L27

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_67.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Common
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix

theorem CrossDiaZero.natSmul_mem_of_sup {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E))
    (t : ℕ) (ht : (t : E) ≠ 0) (z : Fin n → E) (hz : z ∈ L) (y : Fin n → E)
    (hy : y ∈ L ⊔ Submodule.span (𝓞 E) {(t : E)⁻¹ • z}) : ((t : ℕ) : 𝓞 E) • y ∈ L := by sorry
