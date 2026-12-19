-- Prove2me | solution 1 for GlobalTheory.T.eqOffPrime_kernelLattices_of_agreeAway
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:01:12.768139+00:00
-- url     : https://prove2.me/submissions/310a5343-5845-46f1-a748-54aa3a6ff8cd

import Mathlib
import Definitions.hex_d2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOffPrimeKernelLatticesOfAgreeAway
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_76.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOffPrimeKernelLatticesOfAgreeAwayStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_78.hex_da.Thm_GlobalTheory_TwV_Xc_eqOff_kerN_of_sameAway


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => ∀ v (P : HeightOneSpectrum (𝓞 D.host.E)), PrimeOf (D.what₂.places.resChar w) ((sysS H X std).G.P.W v) (J.rho std v) P → ∀ j (hj : j ≤ D.R.m) (La Lb : (sysS H X std).Lt j), SameAway (hT := hT) (H := H) (X := X) std v j La Lb → GL3Theta.EqOff D P ((J.fd std).kerN j La) ((J.fd std).kerN j Lb)) := by
  first | exact @GlobalTheory.TwV.Xc.eqOff_kerN_of_sameAway | exact GlobalTheory.TwV.Xc.eqOff_kerN_of_sameAway | (intros; apply GlobalTheory.TwV.Xc.eqOff_kerN_of_sameAway <;> assumption)
end _root_.GlobalTheory.T
