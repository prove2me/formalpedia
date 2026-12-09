-- Prove2me | Theorems.hex_41.hex_b1.Thm_Formalism_L2_Col_put_mem_kOne_of_not_over
-- name    : Formalism.L2.Col.put_mem_kOne_of_not_over
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:14:55.605171+00:00
-- url     : https://prove2.me/theorems/41b15ef8-7944-5aed-8931-dd4f2b9b60db
-- title:
--   Col: put mem k One of not over
-- statement:
--   The Col construction uses the put mem k One of not over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtHeckeKv.lean#L55-L67

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
variable {hc n}
variable (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.put_mem_kOne_of_not_over {v : HeightOneSpectrum (𝓞 F)} (hST : ∀ P ∈ ST, ¬ IsOver v P) (hSG : ∀ P ∈ SG, ¬ IsOver v P)
    {g : GL (Fin n) (E ⊗[F] v.adicCompletion F)} (hU : rll_put n v g ∈ UAd hc n)
    (hg : g ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n))) : rll_put n v g ∈ K1 hc n ST SG := by sorry
