-- Prove2me | Theorems.hex_39.hex_6b.Thm_GlobalTheory_coh_disjointRestrictEquiv_apply
-- name    : GlobalTheory.coh.disjointRestrictEquiv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:32.326572+00:00
-- url     : https://prove2.me/theorems/396baf8e-d5c8-59da-94c8-cd3ed1dd61f6
-- title:
--   coh: disjoint Restrict Equiv apply
-- statement:
--   The coh construction uses the disjoint Restrict Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L337-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L337-L341

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] {κ : Type w}
  {V : X.Opens} {U : κ → X.Opens}
variable {Y : κ → Scheme.{u}} (j : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (j i)]
  [∀ i, Algebra R Γ(Y i, ⊤)]
  (hj : ∀ i r, (j i).appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y i, ⊤) r)
  (hc : ⨆ i, (j i).opensRange = ⊤)
  (hd : Pairwise fun a b => Disjoint (j a).opensRange (j b).opensRange)

theorem GlobalTheory.coh.disjointRestrictEquiv_apply (F : X.Modules) (n : ℕ) (x : coh F n) (i : κ) :
    coh.disjointRestrictEquiv R j hj hc hd F n x i =
      cohOn.pull (σ := RingHom.id R) (hj i) (G := F.restrict (j i))
        ((Scheme.Modules.restrictAdjunction (j i)).unit.app F) (V := ⊤) (W := ⊤) le_top n x := by sorry
