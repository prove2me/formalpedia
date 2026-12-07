-- Prove2me | solution 2 for GlobalTheory.T.sum_exactExponents_smul_mem_localizedCoeffLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:52:30.001466+00:00
-- url     : https://prove2.me/submissions/238a9bb8-aad3-4020-a17c-867ed82f6802

import Mathlib
import Definitions.hex_a4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExactExponentsSmulMemLocalizedCoeffLattice
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExactExponentsSmulMemLocalizedCoeffLatticeStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_1b.hex_a6.Thm_GlobalTheory_OntoExponentsLat_exZ_sum_smul_mem_locP_delAtr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] (n : ℕ) (emb : ι → E →+* K) (lam : ι → Formalism.BasicNotions.DomWeight n) (L : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E L → ∀ (w : HeightOneSpectrum (𝓞 K)), ∀ x ∈ nabAtr emb lam L, (((Formalism.EigenvalueLevelCeiling.plc w : ℕ) : 𝓞 K) ^ (∑ τ, Formalism.CohomologicalDescent.LA.exZ n n le_rfl (lam τ).natW (Formalism.EigenvalueLevelCeiling.plc w))) • x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (delAtr emb lam L) := by
  first | exact @GlobalTheory.OntoExponentsLat.exZ_sum_smul_mem_locP_delAtr | exact GlobalTheory.OntoExponentsLat.exZ_sum_smul_mem_locP_delAtr | (intros; apply GlobalTheory.OntoExponentsLat.exZ_sum_smul_mem_locP_delAtr <;> assumption)
end _root_.GlobalTheory.T
