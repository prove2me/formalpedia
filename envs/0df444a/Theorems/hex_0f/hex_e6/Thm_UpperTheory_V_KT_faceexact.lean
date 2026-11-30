-- Prove2me | Theorems.hex_0f.hex_e6.Thm_UpperTheory_V_KT_faceexact
-- name    : UpperTheory.V.KT.faceexact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:25:50.065966+00:00
-- url     : https://prove2.me/theorems/0fe61f40-3440-4e98-8ed0-c812e87a1ff1
-- title:
--   KT: faceexact
-- statement:
--   The KT construction uses the faceexact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Faceexact.lean#L58-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Faceexact.lean#L58-L103

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_45.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AltDoubleSum
import Definitions.hex_df.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Faceexact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.faceexact :
    ∀ (I : Type) (S : ∀ n, Set (Fin n → I)) (hS : ConeExtensionAcyclic.FaceClosed S), S 0 = Set.univ → ConeExtensionAcyclic.Acyc S → ∀ m : ℕ,
    KH.FaceExactTo (fun p => {t : Fin (p + 1) → I // t ∈ S (p + 1)})
      (fun p i t => ⟨t.1 ∘ i.succAbove, hS _ t.1 t.2 i⟩) m := by sorry
