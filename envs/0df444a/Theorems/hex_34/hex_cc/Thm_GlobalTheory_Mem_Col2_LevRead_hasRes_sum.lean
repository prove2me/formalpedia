-- Prove2me | Theorems.hex_34.hex_cc.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_sum
-- name    : GlobalTheory.Mem.Col2.LevRead.hasRes_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:10:03.833643+00:00
-- url     : https://prove2.me/theorems/34cc2676-19ca-5add-b11f-061503c4d109
-- title:
--   Lev Read: has Res sum
-- statement:
--   The Lev Read construction uses the has Res sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueEqZeroIff.lean#L302-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueEqZeroIff.lean#L302-L309

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.Mem.Col2.LevRead.hasRes_sum {ι : Type} (s : Finset ι) {z : ι → P.adicCompletion E} {c : ι → 𝓞 E ⧸ P.asIdeal}
    (h : ∀ i, HasRes P (z i) (c i)) : HasRes P (∑ i ∈ s, z i) (∑ i ∈ s, c i) := by sorry
