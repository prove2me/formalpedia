-- Prove2me | Theorems.hex_32.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBG_waveG_cons1
-- name    : Formalism.FourierDecayAlt.P.PBG.waveG_cons1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:48:50.677502+00:00
-- url     : https://prove2.me/theorems/321d7b16-727c-550c-bdfe-5ddb898c5a81
-- title:
--   PBG: wave G cons1
-- statement:
--   The PBG construction uses the wave G cons1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L233-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWave.lean#L233-L242

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBG.waveG_cons1 (Bs : B.RealPlaceData k ρ Wp Wq) (s : ℂ) (t : ℝ) (w : List C.Letter)
    (x : Wd.Ix (Fin (w.length + 1)) → B.Mat k ρ → (Wq →L[ℂ] Wp)) (e' : Wd.Ix (Fin w.length)) :
    KB.waveG Bs s ((true, t) :: w) x (Fin.cons 1 e') =
      KB.waveG Bs s w (fun e => x (Fin.cons 1 e)) e' + s • KB.waveG Bs s w (fun e => x (Fin.cons 0 e)) e' := by sorry
