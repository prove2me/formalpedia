-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr.section_first_vector_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:56.395514+00:00
-- url     : https://prove2.me/submissions/adde898b-8d98-436c-a246-c843ace8c3c2

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_7c.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSIo
import Definitions.hex_f0.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTransfer
import Theorems.hex_e3.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Tr_unitH_uh
import Theorems.hex_62.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_kap_prWv_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {μ μ0 : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} {ζ : ℂ} {h h' : B.Mat k r}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr
theorem _root_.solution (hz : inWb k r z) (hh : h ∈ UWset k r z) (hh' : h' ∈ UWset k r z')
    (hd : NF.muZ k r μ ζ = h * NF.muZ k r μ0 ζ * h') :
    SSn.nu0 k r z z' μ ζ = h *ᵥ SSn.nu0 k r z z' μ0 ζ := by
  unfold SSn.nu0
  rw [hd, ← Matrix.mulVec_mulVec, hh'.2.2, ← Matrix.mulVec_mulVec, kap_prWv_mulVec hz hh, unitH_uh hh.1]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr
