-- Prove2me | Theorems.hex_14.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBH_TQ_mp
-- name    : Formalism.FourierDecayAlt.P.PBH.TQ_mp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:49:32.750705+00:00
-- url     : https://prove2.me/theorems/145a1af4-5435-54fd-990b-d6d547c40da4
-- title:
--   PBH: TQ mp
-- statement:
--   The PBH construction uses the TQ mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurePreservingSndEmptyBlock.lean#L79-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasurePreservingSndEmptyBlock.lean#L79-L119

import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Definitions.hex_d8.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingSndEmptyBlock
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.TQ_mp (σ : Equiv.Perm (Fin j)) :
    MeasurePreserving (TQ (k := k) (ρ := ρ) σ) (((U.muRC k 1 ρ).prod (U.muRC k 1 ρ)).prod (U.muXi k j 0 (1 + ρ) σ))
      (U.muXi k j 1 ρ σ) := by sorry
