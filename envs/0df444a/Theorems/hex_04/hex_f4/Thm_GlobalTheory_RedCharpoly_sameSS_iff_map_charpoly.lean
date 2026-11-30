-- Prove2me | Theorems.hex_04.hex_f4.Thm_GlobalTheory_RedCharpoly_sameSS_iff_map_charpoly
-- name    : GlobalTheory.RedCharpoly.sameSS_iff_map_charpoly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:33:42.304261+00:00
-- url     : https://prove2.me/theorems/04f45c28-9656-5d98-af82-15a9604616b5
-- title:
--   Red Charpoly: same SS iff map charpoly
-- statement:
--   The Red Charpoly construction uses the same SS iff map charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L258-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean#L258-L272

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedCharpoly

theorem GlobalTheory.RedCharpoly.sameSS_iff_map_charpoly {O k G M M' N N' : Type} [CommRing O] [Nontrivial O] [Field k] [Algebra O k]
    (hk : Function.Surjective (algebraMap O k)) [Group G] [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] [AddCommGroup M'] [Module O M'] [Module.Free O M'] [Module.Finite O M']
    [AddCommGroup N] [Module O N] [AddCommGroup N'] [Module O N']
    (π : Representation O G M) (π' : Representation O G M') (α : Representation O G N)
    (α' : Representation O G N') (e : N ≃ₗ[O] k ⊗[O] M) (e' : N' ≃ₗ[O] k ⊗[O] M')
    (he : ∀ g x, e (α g x) = (π g).baseChange k (e x)) (he' : ∀ g x, e' (α' g x) = (π' g).baseChange k (e' x)) :
    SameSS α α' ↔ ∀ g, (LinearMap.charpoly (π g)).map (algebraMap O k) =
      (LinearMap.charpoly (π' g)).map (algebraMap O k) := by sorry
