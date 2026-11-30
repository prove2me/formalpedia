-- Prove2me | Theorems.hex_08.hex_5b.Thm_UpperTheory_V_Hi_Sp_free_map
-- name    : UpperTheory.V.Hi.Sp.free_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:22:15.372516+00:00
-- url     : https://prove2.me/theorems/085bd83c-6530-4cb3-ad01-38a30e83c5bb
-- title:
--   Sp: free map
-- statement:
--   The Sp construction uses the free map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/FreeMap.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/FreeMap.lean#L14-L22

import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
import Definitions.hex_e2.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlOrd
import Definitions.hex_4e.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_ClFinMulVec
import Definitions.hex_72.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdBCMapOrd
import Definitions.hex_7c.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_FnIndep
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_bc.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_FreeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp)

theorem UpperTheory.V.Hi.Sp.free_map {A B : Type} [CommRing A] [CommRing B] (x : A →+* B) {m : ℕ} (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ)
    (U : Subgroup X.Ub) (h : X.Free τ θ U) :
    X.Free ((Matrix.GeneralLinearGroup.map x).comp τ) ((Units.map x.toMonoidHom).comp θ) U := by sorry
