-- Prove2me | solution 1 for Formalism.L2.Col.resChar_QE_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:54.663575+00:00
-- url     : https://prove2.me/submissions/4afeda7a-c7db-4a91-8b37-9c5ce348fd9a

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Theorems.hex_af.hex_56.Thm_Formalism_L2_Col_mem_QE
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_51.hex_fe.Thm_Formalism_L2_DIV_d_other
import Theorems.hex_2f.hex_30.Thm_Formalism_L2_DIV_mem_tupGrp
import Theorems.hex_df.hex_b6.Thm_Formalism_L2_DIV_residue_character_ramified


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.EigenvalueLevelCeiling
variable {X : Fields} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable {sel}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hsel : IsSel X sel) (P : HeightOneSpectrum (𝓞 X.E)) (hP : P ∈ QE sel (mu : Chr X.F X.E X.K)) :
    resChar (mu : Chr X.F X.E X.K) P ≠ 1 := by
  obtain ⟨v, hv, rfl⟩ := (mem_QE sel mu P).mp hP
  obtain ⟨⟨P1, P2, hne, hsp⟩, -, -⟩ := mu.good hv
  have hm := (mem_tupGrp (mu : Chr X.F X.E X.K)).mp mu.2
  have hR := residue_character_ramified X.F X.E X.K hX.rankE (mu : Chr X.F X.E X.K) hm.2.2.1 hm.2.1
  by_cases h1 : sel v = P1
  · rw [h1]; exact (hR v P1 P2 hne hsp).mp hv
  · by_cases h2 : sel v = P2
    · rw [h2]; exact (hR v P2 P1 hne.symm (by rw [hsp, mul_comm])).mp hv
    · exact absurd (hsel v) (d_other hsp h1 h2)
end Formalism.L2.Col
