-- Prove2me | Theorems.hex_2c.hex_f5.Thm_GlobalTheory_Mem_R3_DefLatBC_gaMat_sum
-- name    : GlobalTheory.Mem.R3.DefLatBC.gaMat_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:48:26.038593+00:00
-- url     : https://prove2.me/theorems/2cf58801-3d67-5fc1-b155-d94563907286
-- title:
--   Def Lat BC: ga Mat sum
-- statement:
--   The Def Lat BC construction uses the ga Mat sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L304-L306

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}

theorem GlobalTheory.Mem.R3.DefLatBC.gaMat_sum (S : CSD K) (r : Representation K G S.Forms) {ι : Type} (s : Finset ι) (a : ι → MonoidAlgebra K G) :
    S.gaMat r (∑ i ∈ s, a i) = ∑ i ∈ s, S.gaMat r (a i) := by sorry
