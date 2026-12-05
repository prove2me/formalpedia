-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.pd_id
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:57:59.225274+00:00
-- url     : https://prove2.me/submissions/afeeb4aa-6a20-4e50-84b7-15c82248af2e

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Theorems.hex_45.hex_eb.Thm_CrystallineSemistableComparison_HT_pd_pull_eq
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_b5.hex_6c.Thm_CrystallineSemistableComparison_pt_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open PAlg
theorem solution {O : Type} [CommRing O] {F : B.Fn O} {b : Base} {h : b.t = 1} {κ : O →+* b.R ⧸ b.I} {Λ : Type} [CommRing Λ]
    {c : Λ →+* b.R} {σ : b.R →+* b.R} (m : Mor (F.cr b h κ) (F.cr b h κ) σ) (hc : ∀ a, σ (c a) = c (RingHom.id Λ a))
    (hσ : ∀ r, σ r = r) (hpt : ∀ (B₀ : CommRingCat.{0}) (y : (F.cr b h κ).Pt.obj B₀), (m.pt.app B₀ y).1.2 = y.1.2)
    (r j : ℕ) (x : CH.H (B.pdS (F.cr b h κ) c r).fn j) : (pdOm (c := c) (c' := c) m (RingHom.id Λ) hc r).pull j x = x := by
  exact (pd_pull_eq (pdOm (c := c) (c' := c) m (RingHom.id Λ) hc r) (CH.Mor.id _)
    (fun T => crHom (T := m.obj T) (T' := T) (RingHom.id T.B) (fun r => congrArg T.i (hσ r)) (DPMorphism.id T.δ).isDPMorphism
      fun h => (pt_id _ h _).trans (hpt _ _)) (fun _ _ => rfl) (fun _ _ _ _ => rfl) j x).trans
    (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id Λ) (CH.Mor.id _) (CH.Mor.id _) j x).2
