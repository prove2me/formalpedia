-- Prove2me | Theorems.hex_06.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_Asm_Kset_uw
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm.Kset_uw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:26:29.021715+00:00
-- url     : https://prove2.me/theorems/0678f1ea-49a3-57a6-8e33-fa20e0f613bc
-- title:
--   Asm: Kset uw
-- statement:
--   The Asm construction uses the Kset uw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoAssembly.lean#L78-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoAssembly.lean#L78-L107

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_92.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
variable [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm.Kset_uw {z b : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {f : ℂ → ℂ}
    (hrep : IsCRepOn (UWset k r z) π) (hcont : ContinuousOn π (UWset k r z)) {h : Mx k r} (hh : h ∈ UWset k r z)
    {x : Wp} (hx : x ∈ Kset k r z b π f) : π h x ∈ Kset k r z (h *ᵥ b) π f := by sorry
