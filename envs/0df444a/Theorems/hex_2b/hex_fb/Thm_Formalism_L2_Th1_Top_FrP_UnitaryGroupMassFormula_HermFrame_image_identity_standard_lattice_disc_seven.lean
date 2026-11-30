-- Prove2me | Theorems.hex_2b.hex_fb.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_image_identity_standard_lattice_disc_seven
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.image_identity_standard_lattice_disc_seven
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:33.356678+00:00
-- url     : https://prove2.me/theorems/2bfb82ad-c3f1-4dfa-89a5-b1d5943cc075
-- title:
--   Herm Frame: image identity standard lattice disc seven
-- statement:
--   The Herm Frame construction uses the image identity standard lattice disc seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/RelativeIndexIdentityLatticeDiscSeven.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/RelativeIndexIdentityLatticeDiscSeven.lean#L105-L110

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.image_identity_standard_lattice_disc_seven :
    imgLat ((LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) : (Fin 4 × Fin 1 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 1 → ℂ))
      (pow4 (stdLat L7 (Fin 1))) = stdLat L7 (Fin 4 × Fin 1) := by sorry
