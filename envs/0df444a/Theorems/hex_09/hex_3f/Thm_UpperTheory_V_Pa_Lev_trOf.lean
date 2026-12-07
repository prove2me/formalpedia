-- Prove2me | Theorems.hex_09.hex_3f.Thm_UpperTheory_V_Pa_Lev_trOf
-- name    : UpperTheory.V.Pa.Lev.trOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:05:15.972794+00:00
-- url     : https://prove2.me/theorems/093fbc0c-4773-5f31-94ad-f671760de3e2
-- title:
--   Lev: tr Of
-- statement:
--   The Lev construction uses the tr Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/TrOfCommdc.lean#L379-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/TrOfCommdc.lean#L379-L390

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_f5.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomSum
import Definitions.hex_2f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkNorm
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_a7.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_TrOfCommdc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Pa.Lev.trOf :
    ∀ (L : Type) [Field L] [NumberField L] (n q : ℕ) (w : Fin q → Plc L) (l : ℕ) (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (GV n w) M) (x δ : ∀ j, ((w j).adicCompletion L)ˣ) (T : ThData l ρ x δ), (∀ j, IsGenMod _ (ellC l _) (δ j)) → (∀ j i (m : fixd ρ (UC n w fun _ => ellC l _)), (T.act1 (1 + yV A j i) m : M) = ρ (atJ n w j (diagT _ (Fin n) (Pi.mulSingle i (δ j)))) m) ∧ ∃ tr : fixd ρ (UC n w fun _ => ellC l _) →ₗ[A] fixd ρ (UC n w fun _ => ⊤), (∀ m, (tr m : M) = dc ρ (UIw n w) (UIw1 l n w) 1 m) ∧ ∀ j i m, tr (T.act1 (uV A j i) m) = T.actw (MvPolynomial.X (j, i)) (tr m) := by sorry
