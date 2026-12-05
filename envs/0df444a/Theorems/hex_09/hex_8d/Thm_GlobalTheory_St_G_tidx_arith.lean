-- Prove2me | Theorems.hex_09.hex_8d.Thm_GlobalTheory_St_G_tidx_arith
-- name    : GlobalTheory.St.G.tidx_arith
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:18:58.459223+00:00
-- url     : https://prove2.me/theorems/098dbca5-d517-5028-8b27-464ca89ca4f7
-- title:
--   G: tidx arith
-- statement:
--   The G construction uses the tidx arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLatticeLevelLocalDualQuotientLengthOne.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLatticeLevelLocalDualQuotientLengthOne.lean#L15-L34

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
import Definitions.hex_74.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceDualQuotientComponentsIffStatement
import Definitions.hex_17.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimeSqLeLocalHermitianDualIndexStatement
import Definitions.hex_6d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHermitianDualQuotientCyclicSplitPlaceStatement
import Definitions.hex_84.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLocalRelIndexDvdHermitianDualStatement
import Definitions.hex_b0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLevelLocalDualQuotientLengthOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G

theorem GlobalTheory.St.G.tidx_arith {ι : Type} (s : Finset ι) (r : ι → ℕ) (T f : ℕ) (hT : T.Prime) (hcard : s.card = f)
    (hdvd : ∏ i ∈ s, r i ∣ T ^ (2 * f)) (hlow : ∀ i ∈ s, r i ≠ 0 → T ^ 2 ≤ r i) : ∀ i ∈ s, r i = T ^ 2 := by sorry
