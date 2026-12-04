-- Prove2me | solution 1 for GlobalTheory.Mem.LiftTheta.lin_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:35:39.624328+00:00
-- url     : https://prove2.me/submissions/cde64067-d8fa-4655-97fd-979685d4ab7e

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_af.hex_39.Thm_GlobalTheory_Mem_LiftTheta_semi_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {N H : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]
omit [NumberField K]
namespace GlobalTheory.Mem.LiftTheta
theorem _root_.solution {d : ℕ} (w : (Fin d → K) →ₛₗ[σ] H) (y : Fin d → K) :
    lin (fun k => w (Pi.single k 1)) (cpt σ y) = w y := (semi_expand w y).symm
end GlobalTheory.Mem.LiftTheta
