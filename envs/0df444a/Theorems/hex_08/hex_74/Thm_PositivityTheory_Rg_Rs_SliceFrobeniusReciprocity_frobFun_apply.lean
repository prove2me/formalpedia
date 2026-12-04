-- Prove2me | Theorems.hex_08.hex_74.Thm_PositivityTheory_Rg_Rs_SliceFrobeniusReciprocity_frobFun_apply
-- name    : PositivityTheory.Rg.Rs.SliceFrobeniusReciprocity.frobFun_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:10:24.997472+00:00
-- url     : https://prove2.me/theorems/08743acc-55a7-58f6-a7a8-42b2887186ba
-- title:
--   Slice Frobenius Reciprocity: frob Fun apply
-- statement:
--   The Slice Frobenius Reciprocity construction uses the frob Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/FrobRecipHolds.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/FrobRecipHolds.lean#L31-L33

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_75.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_FrobRecipHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.PRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.SliceFrobeniusReciprocity
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N c : ℕ} {n : Fin c → ℕ} {h : ∑ i, n i = N} {σ' : SmIrr (GL (Fin N) k)} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (∀ i, GL (Fin (n i)) k) W} {ℓ : σ'.V →ₗ[ℂ] W}

theorem PositivityTheory.Rg.Rs.SliceFrobeniusReciprocity.frobFun_apply (hℓ : ∀ (p : parab k (stdBlocks n h)) (v : σ'.V),
      ℓ (σ'.ρ p v) = ρ (leviProj k (stdBlocks n h) p) (ℓ v)) (v : σ'.V) (g : GL (Fin N) k) :
    (frobFun hℓ v).1.1 g = ℓ (σ'.ρ g v) := by sorry
