-- Prove2me | Theorems.hex_31.hex_28.Thm_GlobalTheory_NewRecip_local_pair
-- name    : GlobalTheory.NewRecip.local_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:45:36.126253+00:00
-- url     : https://prove2.me/theorems/31286cde-e18b-5af1-b898-2fe53d1081ec
-- title:
--   New Recip: local pair
-- statement:
--   The New Recip construction uses the local pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityRelaxedSelmerDualSelmerNewPlace.lean#L126-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityRelaxedSelmerDualSelmerNewPlace.lean#L126-L184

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
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {i : X.Tw}

theorem GlobalTheory.NewRecip.local_pair (hT : TameLocal) {n : ℕ} (hn : 0 < n) {R W W' : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [TopologicalSpace W] [DiscreteTopology W] [AddCommGroup W'] [Module R W'] [TopologicalSpace W'] [DiscreteTopology W']
    {ρ : Representation R (GE N) W} {ρ' : Representation R (GE N) W'} {B : W →+ W' →+ ZMod (X.l i ^ n)}
    (hc : ContAction ρ')
    (hB : ∀ g x y, B (ρ g x) (ρ' g y) =
      ((cycMod D.host.E N.Om (X.l i) n g : (ZMod (X.l i ^ n))ˣ) : ZMod (X.l i ^ n)) * B x y)
    (hW : ∀ m : W', X.l i ^ n • m = 0)
    {ζ : N.Om} (hζ : IsPrimitiveRoot ζ (X.l i ^ n)) {inv : InvFam D.host.E N.Om (X.l i) n}
    (hinv : IsLocalInvariants ζ inv) {P : PlE D.host} (hl : P ∉ placesOver D.host.E (X.l i))
    (hq : normV P ≡ 1 [MOD X.l i ^ n])
    (hP : ∀ g ∈ DecV N P, (∀ m, ρ g m = m) ∧ (∀ m, ρ' g m = m) ∧ cycMod D.host.E N.Om (X.l i) n g = 1)
    (hP' : ∀ g ∈ DecV N P, (∀ m, ρ (cConj X g) m = m) ∧ (∀ m, ρ' (cConj X g) m = m) ∧
      cycMod D.host.E N.Om (X.l i) n (cConj X g) = 1) {M : ℕ} (hM : 1 ≤ M)
    (d : GE N →* Multiplicative (ZMod (X.l i ^ M))) (hd : IsOpen (d.ker : Set (GE N))) {γ φ : GE N}
    (hγ : γ ∈ Ine (F := D.host.E) (N.plOm.1 P)) (hdγ : d γ = Multiplicative.ofAdd 1)
    (hφ : IsFrob (N.plOm.1 P) (normV P) φ) :
    ∃ u : (ZMod (X.l i ^ n))ˣ, ∀ (x : Z1 ρ) (y : Z1 ρ'),
      (∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 P), y.1 σ = 0) →
      (∀ σ ∈ Ine (F := D.host.E) (moveVal X.cc (N.plOm.1 P)), y.1 σ = 0) →
      inv _ (Submodule.Quotient.mk (locZ (N.plOm.1 P) (cupZ hc hB x y))) = (u : ZMod (X.l i ^ n)) * B (x.1 γ) (y.1 φ) ∧
      inv _ (Submodule.Quotient.mk (locZ (moveVal X.cc (N.plOm.1 P)) (cupZ hc hB x y))) =
        -((u : ZMod (X.l i ^ n)) * B (x.1 (cConj X γ)) (y.1 (cConj X φ))) := by sorry
