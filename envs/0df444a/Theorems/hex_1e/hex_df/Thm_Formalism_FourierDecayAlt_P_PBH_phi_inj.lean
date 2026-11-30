-- Prove2me | Theorems.hex_1e.hex_df.Thm_Formalism_FourierDecayAlt_P_PBH_phi_inj
-- name    : Formalism.FourierDecayAlt.P.PBH.phi_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:25:20.751461+00:00
-- url     : https://prove2.me/theorems/1edf3793-b3ae-5f82-a83d-2a6dd34931c0
-- title:
--   PBH: phi inj
-- statement:
--   The PBH construction uses the phi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeisConjInt.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeisConjInt.lean#L20-L35

import Definitions.hex_9d.hex_3f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisMeasConjInv
import Definitions.hex_e3.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisConjInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.phi_inj (ρ : ℕ) : Function.Injective (Dx2.MN.phi (k := k) (ρ := ρ)) := by sorry
