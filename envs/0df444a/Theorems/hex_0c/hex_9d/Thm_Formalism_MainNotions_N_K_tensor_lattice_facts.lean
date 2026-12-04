-- Prove2me | Theorems.hex_0c.hex_9d.Thm_Formalism_MainNotions_N_K_tensor_lattice_facts
-- name    : Formalism.MainNotions.N.K.tensor_lattice_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:17.649012+00:00
-- url     : https://prove2.me/theorems/0c9dc199-2fec-5342-873b-61f18b242074
-- title:
--   K: tensor lattice facts
-- statement:
--   The K construction uses the tensor lattice facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L389-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L389-L427

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
open Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)}
variable (Dd : RingData O X d G t bl) (T : Subalgebra O (X → O)) (ht : 1 ≤ t)
  [∀ k, SMulCommClass Dd.R' O (blockRestrictedRepresentationType bl Dd.ρk k)]

theorem Formalism.MainNotions.N.K.tensor_lattice_facts (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1)
    (ε : G →* Oˣ) :
    let ρ0 := (Dd.ρk 0).toRingHom
    let v₁ := v1Dd Dd T ht hT hrk
    let c1 : Fin (t + 1) := ⟨1, by omega⟩

    ((∀ (a : Dd.R') v x, tensM O _ ρ0 (a • v) x = a • tensM O _ ρ0 v x) ∧
      (∀ m : blockRestrictedRepresentationType bl Dd.ρk 0, Dd.e₁ • m = m → ∃ x, m = tensM O _ ρ0 v₁ x) ∧
      (∀ (a : Dd.R') v, iLM O _ ρ0 (a • v) = a • iLM O _ ρ0 v) ∧
      (∀ (a : Dd.R') v, qVM O _ ρ0 (a • v) = a • qVM O _ ρ0 v) ∧
      (∀ v (x : FractionRing O), tensM O _ ρ0 v (Submodule.Quotient.mk x) = qVM O _ ρ0 (x • iLM O _ ρ0 v)) ∧
      Function.Injective (iLM O _ ρ0) ∧ Function.Surjective (qVM O _ ρ0) ∧
      LinearMap.ker (qVM O _ ρ0) = LinearMap.range (iLM O _ ρ0) ∧
      (∀ v : LatM O (FractionRing O) {a // bl a = 0} ρ0, ∃ c : O, c ≠ 0 ∧ c • v ∈ LinearMap.range (iLM O _ ρ0)) ∧
      Dd.e₁ • v₁ = v₁) ∧

    (∀ a, eveDd Dd T ht hT hrk a = incl O Dd.e₁ a • v₁) ∧ Function.Surjective (eveDd Dd T ht hT hrk) ∧

    (∀ g a, evEDd Dd T ht hT (uElt Dd.r Dd.χ g • a) = evEDd Dd T ht hT a) ∧
    Function.Surjective (evEDd Dd T ht hT) ∧ (∀ a, ∃ c : Dd.R', incl O Dd.E a = c * Dd.E) ∧
    (∀ a (m : blockRestrictedRepresentationType bl Dd.ρk c1),
      incl O Dd.E a • m = ((evEDd Dd T ht hT a : ↥(Ideal.span ({Dd.δO} : Set O))) : O) • m) ∧

    (∀ g b, (FirstSummandSubmodule O Dd.e₁).subtype (firstSummandRep O Dd.r Dd.χ Dd.e₁ ε g b) =
      ((ε g : Oˣ) : O) • (((Dd.χ g : Dd.T'ˣ) : Dd.T') • ((FirstSummandSubmodule O Dd.e₁).subtype b * Dd.r g⁻¹))) ∧
    IsEquivMap (firstSummandRep O Dd.r Dd.χ Dd.e₁ ε) (rhoTwo (Dd.ρk 0) Dd.r Dd.χ ε) (piDd Dd T ht hT hrk) ∧
    (∀ b m, gamM (Dd.ρk 0) (piDd Dd T ht hT hrk b) m = lamDd Dd T ht hT hrk ((FirstSummandSubmodule O Dd.e₁).subtype b • m)) ∧
    Function.Surjective (piDd Dd T ht hT hrk) := by sorry
