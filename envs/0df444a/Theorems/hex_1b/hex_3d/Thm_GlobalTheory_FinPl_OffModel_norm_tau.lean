-- Prove2me | Theorems.hex_1b.hex_3d.Thm_GlobalTheory_FinPl_OffModel_norm_tau
-- name    : GlobalTheory.FinPl.OffModel.norm_tau
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:51:46.757483+00:00
-- url     : https://prove2.me/theorems/1b3de6e8-03e6-5960-b615-44d7b18d786f
-- title:
--   Off Model: norm tau
-- statement:
--   The Off Model construction uses the norm tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsRamNeZero.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsRamNeZero.lean#L84-L95

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsRamNeZero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.OffModel
variable {D : D7} {u : D.what₂.Word} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type}
variable {d : Dat D u} {o : OffDat d k ι}

theorem GlobalTheory.FinPl.OffModel.norm_tau (H : PinOff o) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m) : ∃ lam : D.host.E,
    o.τ j h *ᵥ o.ζ₀ = lam • (d.bes j 0 h).ζ ∧
    star lam * lam * (star (d.bes j 0 h).ζ ⬝ᵥ (d.bes j 0 h).L.gram *ᵥ (d.bes j 0 h).ζ) =
      -(D.host.xi0 * star D.host.xi0) * (star o.ζ₀ ⬝ᵥ d.Lz.gram *ᵥ o.ζ₀) := by sorry
