-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_VanishingCechResidue_proof_0cc3844c37aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:24.115619+00:00
-- url     : https://prove2.me/submissions/d1a3fe0b-10fc-40de-908e-9372a7eb83f4

import Mathlib
import Definitions.hex_0f.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_VanishingCechResidue
import Definitions.hex_57.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ResidueFiniteModel
import Definitions.hex_ec.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ResidueChartTransport
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisAltMore
import Definitions.hex_bf.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqCech
import Definitions.hex_cb.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVanishingCechResidue
import Theorems.hex_b6.hex_83.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_serreVanishing_graded_holds_121eb3bb260d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open RigSymForm
namespace GroundTheory.Heights₂.Heights.KeyFormula
namespace VanishingCechResidue
theorem _root_.solution (hM : ResidueFiniteModel.Statement)
    (hT : ResidueChartTransport.Statement) : VanishingCechResidue.Statement := by
  intro P a ha r x hx b hb
  obtain ⟨𝓜⟩ := hM P a ha r x hx b hb
  obtain ⟨c₀, hc₀⟩ := serreVanishing_graded_holds ℂ r 𝓜.M 𝓜.G 𝓜.finite
  refine ⟨c₀.toNat, fun c hc q φ hφ => hT P a b r x 𝓜 c₀ hc₀ c ?_ q φ hφ⟩
  have := Int.self_le_toNat c₀
  omega
end VanishingCechResidue
end GroundTheory.Heights₂.Heights.KeyFormula
