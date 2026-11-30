-- Prove2me | solution 1 for GlobalTheory.T.wachSaturation_frobenius_mem_up_to_Q_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:23.391787+00:00
-- url     : https://prove2.me/submissions/5a61cea9-db41-4664-ad50-61908b012fd6

import Mathlib
import Definitions.hex_77.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPower
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPowerStatement
import Theorems.hex_84.hex_3e.Thm_P2M_GlobalTheory_NL_PhiSat__D_satM_Q_4cb807ff5562


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T₁ T₂ : Lt K LL) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → ∀ x ∈ GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂), ∃ k : ℕ, W.Q ^ k • W.φD T₂ x ∈ GlobalTheory.NL.Coker.satM l ((W.N T₁).map (mapA W π)) (W.N T₂) := by
  first | exact @GlobalTheory.NL.PhiSat.φD_satM_Q | exact GlobalTheory.NL.PhiSat.φD_satM_Q | (intros; apply GlobalTheory.NL.PhiSat.φD_satM_Q <;> assumption)
end _root_.GlobalTheory.T
