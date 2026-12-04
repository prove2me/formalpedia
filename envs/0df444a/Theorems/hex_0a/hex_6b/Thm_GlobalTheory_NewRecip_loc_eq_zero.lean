-- Prove2me | Theorems.hex_0a.hex_6b.Thm_GlobalTheory_NewRecip_loc_eq_zero
-- name    : GlobalTheory.NewRecip.loc_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:45:22.653675+00:00
-- url     : https://prove2.me/theorems/0a6b3f35-281d-5cba-aac5-3d851cb44d92
-- title:
--   New Recip: loc eq zero
-- statement:
--   The New Recip construction uses the loc eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityRelaxedSelmerDualSelmerNewPlace.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityRelaxedSelmerDualSelmerNewPlace.lean#L82-L95

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_f8.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernel
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocyclePowStatement
import Definitions.hex_73.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCupProductInvariantUnramifiedHomStatement
import Definitions.hex_24.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityRelaxedSelmerDualSelmerNewPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate GlobalTheory.AntiRamConj GlobalTheory.UnramCocycle
open GlobalTheory GlobalTheory.NewRecip
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [DiscreteTopology M] [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  {ρ : Representation R (G F Ω) M} {ρ' : Representation R (G F Ω) M'} {P : M →+ M' →+ ZMod (l ^ n)}
omit [NumberField F]

theorem GlobalTheory.NewRecip.loc_eq_zero (hc : ContAction ρ')
    (hP : ∀ g x y, P (ρ g x) (ρ' g y) = ((cycMod F Ω l n g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) * P x y)
    (x : Z1 ρ) (y : Z1 ρ') (A : ValuationSubring Ω) (m : M') (hm : ∀ g ∈ Dec (F := F) A, y.1 g = ρ' g m - m) :
    (Submodule.Quotient.mk (locZ A (cupZ hc hP x y)) : H2 _) = 0 := by sorry
