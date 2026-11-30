-- Prove2me | Theorems.hex_02.hex_ab.Thm_UpperTheory_V_Pa_Core_patchedModule_annihilator_le_comap_iff_ideal_le
-- name    : UpperTheory.V.Pa.Core.patchedModule_annihilator_le_comap_iff_ideal_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:32:23.511824+00:00
-- url     : https://prove2.me/theorems/02abbaf3-82f7-4126-b489-723b76653015
-- title:
--   Core: patched Module annihilator le comap iff ideal le
-- statement:
--   The Core construction uses the patched Module annihilator le comap iff ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/PatchedModuleAnnihilatorLeComapIffIdealLe.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/PatchedModuleAnnihilatorLeComapIffIdealLe.lean#L13-L28

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_99.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaSuppBc
import Definitions.hex_22.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_PatchedModuleAnnihilatorLeComapIffIdealLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct

theorem UpperTheory.V.Pa.Core.patchedModule_annihilator_le_comap_iff_ideal_le :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G0.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (J : Ideal B) (D : ℕ) (A : TWAut u J Unit D T) (W : RRObj Λ A) (m : RMaps W), Function.Surjective m.π → ∀ P : Ideal (Spo A), P.IsPrime → (Module.annihilator W.R (X0 m) ≤ P.comap m.π ↔ J ≤ P.comap (algebraMap B (Spo A))) := by sorry
