-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.ip_sharp_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:38:49.154684+00:00
-- url     : https://prove2.me/submissions/d48ebee1-451c-449a-8d1a-b9bc054b88c0

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_19.hex_02.Thm_Formalism_L2_Col_GSD_Ev_extend_eq_ip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (hG : IsUnit E.gram.det) (ℓ : S.V →ₛₗ[σ] ℂ) (x : S.V) : E.ip (E.sharp ℓ) (E.ev x) = ℓ x := by
  rw [← E.extend_eq_ip hG, E.extend_ev]
end Formalism.L2.Col.GSD.Ev
