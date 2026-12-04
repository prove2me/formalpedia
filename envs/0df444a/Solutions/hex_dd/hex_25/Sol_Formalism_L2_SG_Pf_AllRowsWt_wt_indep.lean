-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsWt.wt_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:29:25.876412+00:00
-- url     : https://prove2.me/submissions/39efeab3-2211-4386-8aa2-04b1f113ae13

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Theorems.hex_20.hex_82.Thm_Formalism_L2_SG_Pf_AllRowsWt_eJ_conj
import Theorems.hex_ce.hex_06.Thm_Formalism_L2_SG_Pf_AllRowsWt_exists_shift
import Theorems.hex_97.hex_e8.Thm_Formalism_L2_SG_Pf_AllRowsTr_tau_conj
import Theorems.hex_28.hex_57.Thm_UpperTheory_Mu_exists_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}
namespace Formalism.L2.SG.Pf.AllRowsWt
theorem _root_.solution (ψ ψ' : AddChar (ZMod g) ℂ) (h : ψ ≠ 1) (h' : ψ' ≠ 1) (e : MonoidAlgebra ℂ (GL (Fin N) (ZMod g)))
    (hc : ∀ y, e * y = y * e) :
    (eJ g N kk s ψ' * e).coeff 1 = (eJ g N kk s ψ * e).coeff 1 ∧ (eJ g N kk s ψ').coeff 1 = (eJ g N kk s ψ).coeff 1 := by
  obtain ⟨c, hc0, rfl⟩ := exists_shift ψ ψ' h h'
  rw [← eJ_conj (N := N) kk s c hc0 ψ]
  constructor
  · rw [mul_assoc _ (MonoidAlgebra.single _ 1) e, ← hc (MonoidAlgebra.single _ 1), ← mul_assoc,
      mul_assoc _ (eJ g N kk s ψ) e]
    exact tau_conj _ _
  · exact tau_conj _ _
end Formalism.L2.SG.Pf.AllRowsWt
