-- Prove2me | solution 1 for GlobalTheory.loc_compan_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:31:45.555593+00:00
-- url     : https://prove2.me/submissions/b2125bfc-811f-4ba7-8cb3-5ab2f4b49bc2

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
import Theorems.hex_41.hex_49.Thm_GlobalTheory_CompanLoc_compan_le_loc
import Theorems.hex_59.hex_bd.Thm_GlobalTheory_CompanLoc_le_locS
import Theorems.hex_58.hex_53.Thm_GlobalTheory_CompanLoc_locS_le_of_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory
theorem solution : ∀ {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (sp : Spaces R F E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (Q : Ideal (𝓞 E)) (Λ Λ₁ : Submodule (𝓞 E) (Fin N → E)),
    Λ.FG → Λ₁.FG → Formalism.HermitianLatticesTheory.loc (K := E) Q Λ = Formalism.HermitianLatticesTheory.loc (K := E) Q Λ₁ →
    Formalism.HermitianLatticesTheory.loc (K := E) Q (compan (sp := sp) J a Λ) = Formalism.HermitianLatticesTheory.loc (K := E) Q (compan (sp := sp) J a Λ₁) := by
  intro R F E _ _ _ _ _ _ sp N J a Q Λ Λ₁ hfg hfg₁ h
  have h1 : Λ ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q Λ₁ := (CompanLoc.le_locS _ Λ).trans h.le
  have h2 : Λ₁ ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q Λ := (CompanLoc.le_locS _ Λ₁).trans h.ge
  exact le_antisymm (CompanLoc.locS_le_of_le _ (CompanLoc.compan_le_loc sp J a Q Λ Λ₁ hfg₁ h1 h2))
    (CompanLoc.locS_le_of_le _ (CompanLoc.compan_le_loc sp J a Q Λ₁ Λ hfg h2 h1))
