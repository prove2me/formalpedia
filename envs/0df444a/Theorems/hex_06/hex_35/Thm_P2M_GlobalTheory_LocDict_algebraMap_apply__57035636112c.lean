-- Prove2me | Theorems.hex_06.hex_35.Thm_P2M_GlobalTheory_LocDict_algebraMap_apply__57035636112c
-- name    : P2M_GlobalTheory_LocDict_algebraMap_apply__57035636112c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:21.539494+00:00
-- url     : https://prove2.me/theorems/06354dc9-fbaf-55f6-90cb-438402bc77d0
-- title:
--   P2 M Global Theory Loc Dict algebra Map apply  57035636112c: P2 M Global Theory Loc Dict algebra Map apply  57035636112c
-- statement:
--   The P2 M Global Theory Loc Dict algebra Map apply  57035636112c construction uses the P2 M Global Theory Loc Dict algebra Map apply  57035636112c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapApply.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapApply.lean#L18-L19

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LocDict
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F

theorem P2M_GlobalTheory_LocDict_algebraMap_apply__57035636112c (a : 𝓞 F) (w : HeightOneSpectrum (𝓞 F)) :
    algebraMap (𝓞 F) 𝔸 a w = algebraMap (𝓞 F) (w.adicCompletion F) a := by sorry

alias «GlobalTheory».«LocDict».«algebraMap_apply'» := P2M_GlobalTheory_LocDict_algebraMap_apply__57035636112c
