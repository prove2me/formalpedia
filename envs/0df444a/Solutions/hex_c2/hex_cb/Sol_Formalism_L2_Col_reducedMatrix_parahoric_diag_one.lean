-- Prove2me | solution 1 for Formalism.L2.Col.reducedMatrix_parahoric_diag_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:23.855534+00:00
-- url     : https://prove2.me/submissions/2b98a2ac-d248-4de9-a0dd-f9f8a96aac97

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_54.hex_96.Thm_Formalism_L2_Col_framePos_lt
import Theorems.hex_0a.hex_52.Thm_Formalism_L2_Col_frameEntry_integral_of_stabilizer
import Theorems.hex_9e.hex_4a.Thm_Formalism_L2_Col_reducedMatrix_eq_reduction_frameEntry
import Theorems.hex_5a.hex_f8.Thm_Formalism_L2_Col_JGsym_entry
import Theorems.hex_b0.hex_27.Thm_Formalism_L2_Col_ciIntAt_one
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_cb.hex_95.Thm_Formalism_L2_Col_ciRed_of_div
import Theorems.hex_a1.hex_d5.Thm_Formalism_L2_Col_redP_one
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Col_redP_sub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hκ : κ ∈ LocE.JGsym P q k₀ rS r t n c)
    (l : Fin (n + c)) (hl : LocE.fPos k₀ c n l.1 < r) : ob2M P q κ l l = 1 := by
  have hq0 := ciQ_ne_zero hu
  rw [reducedMatrix_eq_reduction_frameEntry hk]
  have hp := framePos_lt hk l.2
  generalize LocE.fPos k₀ c n l.1 = p at hp hl ⊢
  have h := JGsym_entry hq0 hk hr.le hκ hp hl hp (Or.inl le_rfl)
  rw [if_pos rfl] at h
  have h2 := (ciRed_of_div hq hq0 h).2
  rw [redP_sub (frameEntry_integral_of_stabilizer hq0 hk hp hp hκ.1) ciIntAt_one, redP_one, sub_eq_zero] at h2
  exact h2
end Formalism.L2.Col
