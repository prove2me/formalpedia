-- Prove2me | solution 1 for GlobalTheory.AdelicFrame.exists_idem_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:20:21.168263+00:00
-- url     : https://prove2.me/submissions/f08f0a8f-9b0c-423d-8fbd-33ec0e94dcd0

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Theorems.hex_8e.hex_ac.Thm_GlobalTheory_AdLat_integral_finiteAdele_complete_separated
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicFrame
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct Matrix nonZeroDivisors
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicFrame
theorem _root_.solution (m : ℕ) (hm : 0 < m) :
    ∃ f ∈ Formalism.UG.intAd F, f * f = f ∧ (∃ w ∈ Formalism.UG.intAd F, f = (m : FiniteAdeleRing (𝓞 F) F) * w) ∧
      ∀ n : ℕ, 0 < n → m.Coprime n → ∃ w ∈ Formalism.UG.intAd F, 1 - f = (n : FiniteAdeleRing (𝓞 F) F) * w := by
  obtain ⟨h1, h2⟩ := integral_finiteAdele_complete_separated F
  refine GlobalTheory.IdealIdele.exists_idem (Formalism.UG.intAd F) (fun y hy => h1 y fun N hN => ?_) (fun x hx hc => ?_) m hm
  · obtain ⟨w, hw, e⟩ := hy N hN
    exact ⟨w, hw, by rw [nsmul_eq_mul]; exact e⟩
  · obtain ⟨y, hy⟩ := h2 x hx fun N k hN hk => by
      obtain ⟨w, hw, e⟩ := hc N k hN hk
      exact ⟨w, hw, by rw [nsmul_eq_mul]; exact e⟩
    refine ⟨y, ?_, fun N hN => ?_⟩
    · obtain ⟨a, ha, e⟩ := hy 1 one_pos
      rw [e, one_smul]
      exact add_mem (hx 1) ha
    · obtain ⟨a, ha, e⟩ := hy N hN
      exact ⟨a, ha, by rw [← nsmul_eq_mul]; exact e⟩
end GlobalTheory.AdelicFrame
