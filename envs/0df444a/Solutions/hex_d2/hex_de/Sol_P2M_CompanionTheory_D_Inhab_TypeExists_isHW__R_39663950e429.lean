-- Prove2me | solution 1 for P2M_CompanionTheory_D_Inhab_TypeExists_isHW__R_39663950e429
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:11.779871+00:00
-- url     : https://prove2.me/submissions/fbe94a6f-1640-4cc3-95e7-5d7ac0fcf9dd

import Definitions.hex_ae.hex_63.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_HWRepD
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_39.hex_dc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_ExpEntry
import Definitions.hex_f6.hex_5e.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeExists
import Theorems.hex_9c.hex_a3.Thm_CompanionTheory_D_Inhab_TypeExists_fm_unitB
import Theorems.hex_46.hex_5d.Thm_P2M_CompanionTheory_D_Inhab_TypeExists__R_isRepW_f9370f75e33e
import Theorems.hex_73.hex_86.Thm_P2M_CompanionTheory_D_Inhab_TypeExists_ecRep__R_f1810a58d96d
import Theorems.hex_73.hex_77.Thm_CompanionTheory_D_Inhab_HWRep_D_diag
import Theorems.hex_f0.hex_d7.Thm_CompanionTheory_D_Inhab_HWRep_D_upper
import Theorems.hex_7b.hex_28.Thm_Formalism_FourierDecayAlt_P_QrD_ecRep_eq
import Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_QrD_frame_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeExists
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P CompanionTheory.D.Inhab
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {B : Fin k → Fin (2 * r + k + 1) → ℂ}
variable {ν : Fin k → ℤ} (R : HWRep k ν)
namespace CompanionTheory.D.Inhab.TypeExists
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) (hB : IsFrameOf k r [z] B) :
    IsHW (EB (πR R B) B) (fun a => (ν a : ℂ)) (WithLp.toLp 2 R.v0) := by
  have hπ := πR_isRepW R hz hT hB
  have e : ∀ a b, EB (πR R B) B a b (WithLp.toLp 2 R.v0) = WithLp.toLp 2 (R.D (Matrix.single a b 1) *ᵥ R.v0) := by
    intro a b
    rw [← fm_unitB hB, ← ecRep_πR R hB _ (WithLp.toLp 2 R.v0),
      QrD.ecRep_eq hπ.1 hπ.2 (QrD.frame_lie hB a b).1 (QrD.frame_lie hB a b).2]
    rfl
  exact ⟨fun a => by rw [e, R.D_diag]; rfl, fun a b hab => by rw [e, R.D_upper hab]; rfl⟩
end CompanionTheory.D.Inhab.TypeExists
