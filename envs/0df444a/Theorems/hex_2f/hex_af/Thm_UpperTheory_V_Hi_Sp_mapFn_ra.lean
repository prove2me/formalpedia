-- Prove2me | Theorems.hex_2f.hex_af.Thm_UpperTheory_V_Hi_Sp_mapFn_ra
-- name    : UpperTheory.V.Hi.Sp.mapFn_ra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:58:57.88561+00:00
-- url     : https://prove2.me/theorems/2faf2229-5f68-462f-a77a-7899c3234ce0
-- title:
--   Sp: map Fn ra
-- statement:
--   The Sp construction uses the map Fn ra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/FreeMap.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/FreeMap.lean#L24-L31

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

theorem UpperTheory.V.Hi.Sp.mapFn_ra {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ} (τ : X.Ub →* GL (Fin m) A) (u : X.Ub)
    (f : X.Fn A m) : X.mapFn (B := B) (X.ra τ u f) =
      X.ra ((Matrix.GeneralLinearGroup.map (algebraMap A B)).comp τ) u (X.mapFn f) := by sorry
