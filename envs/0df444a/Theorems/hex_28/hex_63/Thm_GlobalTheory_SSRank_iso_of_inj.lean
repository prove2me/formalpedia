-- Prove2me | Theorems.hex_28.hex_63.Thm_GlobalTheory_SSRank_iso_of_inj
-- name    : GlobalTheory.SSRank.iso_of_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:16:10.741923+00:00
-- url     : https://prove2.me/theorems/2863a107-c2e7-497f-a80e-04f0d056a903
-- title:
--   SSRank: iso of inj
-- statement:
--   The SSRank construction uses the iso of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L236-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleConstituentRanksUniqueOfCharpoly.lean#L236-L270

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]

theorem GlobalTheory.SSRank.iso_of_inj (p q : Σ m : ℕ, Γ →* GL (Fin m) K) (hp : IsIrrSub p.2 ⊤) (hq : IsIrrSub q.2 ⊤)
    (φ : (Fin p.1 → K) →ₗ[K] (Fin q.1 → K)) (hφ : Function.Injective φ)
    (hint : ∀ g v, φ (glRep p.2 g v) = glRep q.2 g (φ v)) :
    p.1 = q.1 ∧ ∀ g, ((p.2 g : GL _ _) : Matrix (Fin p.1) (Fin p.1) K).charpoly =
      ((q.2 g : GL _ _) : Matrix (Fin q.1) (Fin q.1) K).charpoly := by sorry
