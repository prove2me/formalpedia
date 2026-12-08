-- Prove2me | Theorems.hex_3a.hex_fd.Thm_GlobalTheory_FinPl_OffModel_offDat_nonempty
-- name    : GlobalTheory.FinPl.OffModel.offDat_nonempty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:52:24.365725+00:00
-- url     : https://prove2.me/theorems/3afdcdad-55d8-5cd5-83b2-c86c1920ea93
-- title:
--   Off Model: off Dat nonempty
-- statement:
--   The Off Model construction uses the off Dat nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsRamNeZero.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsRamNeZero.lean#L36-L52

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsRamNeZero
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

theorem GlobalTheory.FinPl.OffModel.offDat_nonempty (d : Dat D u) (p : ι → SplitPt D k) (hp : ∀ i, HasFrames (p i)) (I : List ι)
    (χ : ι → AddChar k Circle) (hχ : ∀ i, HasConductor (χ i) 1) (hX : ∀ j, 0 < (D.sp.X j).rank) (hL : d.Lz.rank = 1) :
    ∃ o : OffDat d k ι, o.p = p ∧ o.I = I ∧ o.χ = χ := by sorry
