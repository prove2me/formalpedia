-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Lit.strip_down_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:58.817715+00:00
-- url     : https://prove2.me/submissions/242a0a5e-8b85-4a2a-b71c-3ff21f3f7231

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_e2.hex_0a.Thm_Formalism_MainNotions_G_Joints_Lit_antitone_of_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
namespace Formalism.MainNotions.G.Joints.Lit
theorem _root_.solution {n : ℕ} {ν μ : Fin n → ℤ} {b : ℕ} (hν : Antitone ν) (h : HStrip μ ν b) : Antitone μ :=
  by
    obtain ⟨h1, h2, -⟩ := h
    exact antitone_of_succ μ fun a ha => (h1 ⟨a.1 + 1, ha⟩).trans (h2 a ha)
end Formalism.MainNotions.G.Joints.Lit
