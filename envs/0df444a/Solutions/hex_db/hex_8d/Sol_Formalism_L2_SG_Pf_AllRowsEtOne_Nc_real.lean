-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtOne.Nc_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:09.709297+00:00
-- url     : https://prove2.me/submissions/f6567f6c-3791-4f85-8bd5-fe0c4b49660a

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Theorems.hex_b1.hex_bb.Thm_Formalism_L2_SG_Pf_AllRowsGA_selfadj_of_central_idem
import Theorems.hex_aa.hex_6d.Thm_Formalism_L2_SG_Pf_AllRowsWt_tau_eJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
variable (hS : Function.Surjective (rhoX X))
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
namespace Formalism.L2.SG.Pf.AllRowsEtOne
theorem _root_.solution (k : Fin 2) (f : Polynomial (ZMod (D.host.g k))) : Nc ψ₀ k f = ((Nc ψ₀ k f).re : ℂ) := by
  have hc := D.ntypes.eSer_central k f
  have hs := selfadj_of_central_idem _ (D.ntypes.eSer_idem k f) hc
  have h := tau_eJ (kk := D.R.k) (s := D.R.m / 2 - 1) (ψ₀ k) _ (D.ntypes.eSer_idem k f) hc hs
  have hre : Nc ψ₀ k f = ((∑ h, Complex.normSq ((eJ (D.host.g k) D.R.r D.R.k (D.R.m / 2 - 1) (ψ₀ k) *
      D.ntypes.eSer k f).coeff h) : ℝ) : ℂ) := h
  rw [hre, Complex.ofReal_re]
end Formalism.L2.SG.Pf.AllRowsEtOne
