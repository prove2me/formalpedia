-- Prove2me | Theorems.hex_3e.hex_07.Thm_Formalism_MainNotions_N_KFin_mem_image_of_tensor_sum
-- name    : Formalism.MainNotions.N.KFin.mem_image_of_tensor_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:40:33.023897+00:00
-- url     : https://prove2.me/theorems/3e073c83-e61c-5e8c-87cc-4063479f0fbd
-- title:
--   KFin: mem image of tensor sum
-- statement:
--   The KFin construction uses the mem image of tensor sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemImageOfTensorSum.lean#L60-L79

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
variable {O : Type} [CommRing O] [IsDomain O] {Γ : Type} [Group Γ]
  {L : Type} [AddCommGroup L] [Module O L]
  {V : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
  {M : Type} [AddCommGroup M] [Module O M]
  (ρL : Representation O Γ L) (ρV : Representation O Γ V) (ρM : Representation O Γ M)
  (iL : L →ₗ[O] V) (qV : V →ₗ[O] M) (Zf : Submodule (FractionRing O) (Γ → V))

theorem Formalism.MainNotions.N.KFin.mem_image_of_tensor_sum (tens : L →ₗ[O] KO O →ₗ[O] M)
    (htens : ∀ v (x : FractionRing O), tens v (Submodule.Quotient.mk x) = qV (x • iL v))
    {ι : Type} [Fintype ι] (κ : ι → Γ → L) (hκ : ∀ a, (fun g => iL (κ a g)) ∈ Zf)
    (z : coZ1s ρM) (x : ι → KO O) (hz : ∀ g, (z : Γ → M) g = ∑ a, tens (κ a g) (x a)) :
    Submodule.mkQ _ z ∈ ImageOfFiniteCocycles ρM qV Zf := by sorry
