-- Prove2me | Theorems.hex_38.hex_83.Thm_GlobalTheory_LocGrp_eq_embX
-- name    : GlobalTheory.LocGrp.eq_embX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:54:05.853421+00:00
-- url     : https://prove2.me/theorems/38836918-6e2b-5c98-baec-e45720b78696
-- title:
--   Loc Grp: eq emb X
-- statement:
--   The Loc Grp construction uses the eq emb X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L264-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalGroupElementsJacobiBessel.lean#L264-L277

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {K : Type} [Field K] {Z : Type} [Fintype Z] [DecidableEq Z] {m : ℕ}

theorem GlobalTheory.LocGrp.eq_embX {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (F : Frame K m (n ⊕ Fin c)) (M : Matrix (Fin m) (Fin m) K)
    (g₀ : GL n K) (J : Matrix (Fin m) n K) (hJ : ∀ r a, F.β r (Sum.inl a) = J r a) (h1 : M * J = J * g₀.val)
    (h2 : ∀ j, M *ᵥ (fun r => F.β r (Sum.inr j)) = fun r => F.β r (Sum.inr j)) :
    M = F.β * (embX c g₀).val * F.γ := by sorry
