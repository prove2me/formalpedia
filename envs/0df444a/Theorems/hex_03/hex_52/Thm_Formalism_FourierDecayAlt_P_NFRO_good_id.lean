-- Prove2me | Theorems.hex_03.hex_52.Thm_Formalism_FourierDecayAlt_P_NFRO_good_id
-- name    : Formalism.FourierDecayAlt.P.NFRO.good_id
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:27:52.612172+00:00
-- url     : https://prove2.me/theorems/0352ec7b-543d-4e07-94f4-392604f424d0
-- title:
--   NFRO: good id
-- statement:
--   The NFRO construction uses the good id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NfRadOrder0OfRadRed.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NfRadOrder0OfRadRed.lean#L138-L147

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_c4.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx2_good_id
import Theorems.hex_6c.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (T : Module.End ℂ (RadSp k r z z' π π')) (a b : ℂ)
variable {T a b}

theorem Formalism.FourierDecayAlt.P.NFRO.good_id (ha : ∀ Φ Ψ : RadSp k r z z' π π', (Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' id (Φ : Fn k r (Wq →L[ℂ] Wp)) →
        (T Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' id (T Φ : Fn k r (Wq →L[ℂ] Wp)) + a • (Φ : Fn k r (Wq →L[ℂ] Wp))) :
    Good T a b id := by sorry
