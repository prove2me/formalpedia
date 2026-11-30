-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KL.prod_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:43.827757+00:00
-- url     : https://prove2.me/submissions/f92257f4-acb1-4ff9-a34e-69dd85aed85d

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution (P : ℕ → LetA O n) (E : ℤ → ℕ) (e : ℕ) (α : ℕ → ℤ) {s : ℕ} (hs : s < e) (x : ℤ) :
    ∃ R : LetA O n, (∏ t ∈ Finset.range e, P t ^ E (Function.update α s x t)) = P s ^ E x * R ∧
      (∏ t ∈ Finset.range e, P t ^ E (α t)) = P s ^ E (α s) * R := by
  have hm : s ∈ Finset.range e := Finset.mem_range.2 hs
  refine ⟨∏ t ∈ (Finset.range e).erase s, P t ^ E (α t), ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ hm, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro t ht
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  · rw [← Finset.mul_prod_erase _ _ hm]
end Formalism.MainNotions.UnusedSlot80.KL
