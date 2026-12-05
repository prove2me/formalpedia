-- Prove2me | Theorems.hex_2e.hex_00.Thm_UpperTheory_V_AlgRepEndIrreducible_tel_succ
-- name    : UpperTheory.V.AlgRepEndIrreducible.tel_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:10:07.25397+00:00
-- url     : https://prove2.me/theorems/2e000ca3-8971-521b-9b5e-a12f7caf5bd8
-- title:
--   Alg Rep End Irreducible: tel succ
-- statement:
--   The Alg Rep End Irreducible construction uses the tel succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/IsAlgIsoRefl.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/IsAlgIsoRefl.lean#L33-L35

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open UpperTheory UpperTheory.V UpperTheory.V.AlgRepEndIrreducible
variable {X M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M]

theorem UpperTheory.V.AlgRepEndIrreducible.tel_succ {n : ℕ} (a b : Fin (n + 1) → X →ₗ[ℂ] Module.End ℂ M) (f : X →ₗ[ℂ] M) (x : Fin (n + 1) → X) :
    tel (n + 1) a b f x =
      a 0 (x 0) (tel n (Fin.tail a) (Fin.tail b) f (Fin.tail x)) + rp n (Fin.tail b) (Fin.tail x) (f (x 0)) := by sorry
