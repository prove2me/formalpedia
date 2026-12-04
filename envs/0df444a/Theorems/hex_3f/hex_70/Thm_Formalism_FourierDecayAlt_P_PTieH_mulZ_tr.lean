-- Prove2me | Theorems.hex_3f.hex_70.Thm_Formalism_FourierDecayAlt_P_PTieH_mulZ_tr
-- name    : Formalism.FourierDecayAlt.P.PTieH.mulZ_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:27.85608+00:00
-- url     : https://prove2.me/theorems/3f70e7df-0ca7-5cb7-a824-c0c3168d4924
-- title:
--   PTie H: mul Z tr
-- statement:
--   The PTie H construction uses the mul Z tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L134-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtieLevTransportHerOf.lean#L134-L152

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {k r i : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)} {zs zs' : Fin (2 * (r - i) + k + 1) → ℂ} {πs : Mx k (r - i) → (Wp →L[ℂ] Wp)}
  {πs' : Mx k (r - i) → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.PTieH.mulZ_tr (c : Fin r → ℂ) (U : RadSp k r z z' π π' →ₗ[ℂ] RadSp k (r - i) zs zs' πs πs') (hir : i ≤ r)
    (hU : ∀ Φ c'' g, (U Φ : Fn k (r - i) (Wq →L[ℂ] Wp)) c'' g =
      (Φ : Fn k r (Wq →L[ℂ] Wp)) (P5.glue ⟨i, by omega⟩ c (PTie.shiftCf ⟨i, by omega⟩ c''))
        (D.castM (by omega) (ιLev k i (r - i) g)))
    (hz : ∀ g, P5.zeta k r z z' (D.castM (by omega) (ιLev k i (r - i) g)) = P5.zeta k (r - i) zs zs' g)
    (s : ℂ) {Wv : Module.End ℂ (RadSp k r z z' π π')} {Wl : Module.End ℂ (RadSp k (r - i) zs zs' πs πs')}
    (hW : multiplicationOperator Wv (fun _ g => fsv s (P5.zeta k r z z' g)))
    (hWl : multiplicationOperator Wl (fun _ g => fsv s (P5.zeta k (r - i) zs zs' g))) (v : RadSp k r z z' π π') :
    Wl (U v) = U (Wv v) := by sorry
