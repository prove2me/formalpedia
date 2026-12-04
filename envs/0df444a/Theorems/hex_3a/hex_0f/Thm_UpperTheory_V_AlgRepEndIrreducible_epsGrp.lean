-- Prove2me | Theorems.hex_3a.hex_0f.Thm_UpperTheory_V_AlgRepEndIrreducible_epsGrp
-- name    : UpperTheory.V.AlgRepEndIrreducible.epsGrp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:57:50.703693+00:00
-- url     : https://prove2.me/theorems/3a0fe9f3-94bc-50de-b199-fe3a06d49d33
-- title:
--   Alg Rep End Irreducible: eps Grp
-- statement:
--   The Alg Rep End Irreducible construction uses the eps Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/EpsGrp.lean#L74-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/EpsGrp.lean#L74-L94

import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_f2.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_EpsGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct

theorem UpperTheory.V.AlgRepEndIrreducible.epsGrp :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (n : ℕ) (μ : MultilinearMap ℂ (fun _ : Fin n => Matrix (Fin n) (Fin n) ℂ) M) (g g' : Matrix (Fin n) (Fin n) ℂ), g' * g = 1 →
      eps (fun x => μ fun i => g * x i * g') = eps μ := by sorry
