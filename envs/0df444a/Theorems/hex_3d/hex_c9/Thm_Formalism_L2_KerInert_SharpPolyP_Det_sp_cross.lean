-- Prove2me | Theorems.hex_3d.hex_c9.Thm_Formalism_L2_KerInert_SharpPolyP_Det_sp_cross
-- name    : Formalism.L2.KerInert.SharpPolyP.Det.sp_cross
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:14.451977+00:00
-- url     : https://prove2.me/theorems/3dc90ca0-5eb0-5ce1-979b-027051865a08
-- title:
--   Det: sp cross
-- statement:
--   The Det construction uses the sp cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L183-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L183-L214

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}
variable {n : ℕ} (e : Fin n × Fin n → σ)
variable {e}

theorem Formalism.L2.KerInert.SharpPolyP.Det.sp_cross [DecidableEq σ] {D g h : MvPolynomial σ K} (hD : D = g * h) {v w : σ} (hvw : v ≠ w)
    (hgv : degreeOf v g = 1) (hgw : degreeOf w g = 0) (hhv : degreeOf v h = 0) (hhw : degreeOf w h = 1)
    (hm : degreeOf v (rename (fun u => if u = w then v else u) D) ≤ 1) : False := by sorry
