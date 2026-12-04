-- Prove2me | Theorems.hex_06.hex_3a.Thm_GlobalTheory_Mem_R3_DefLatBC_gaMat_sum_single
-- name    : GlobalTheory.Mem.R3.DefLatBC.gaMat_sum_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:05:10.359535+00:00
-- url     : https://prove2.me/theorems/063ae28a-88ed-5ab7-b50b-0ecadee9f243
-- title:
--   Def Lat BC: ga Mat sum single
-- statement:
--   The Def Lat BC construction uses the ga Mat sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L297-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L297-L302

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

theorem GlobalTheory.Mem.R3.DefLatBC.gaMat_sum_single (S : CSD K) (r : Representation K G S.Forms) {ι : Type} (s : Finset ι) (g : ι → G) (c : ι → K) :
    S.gaMat r (∑ i ∈ s, MonoidAlgebra.single (g i) (c i)) = ∑ i ∈ s, c i • S.actMat r (g i) := by sorry
