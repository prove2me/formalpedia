-- Prove2me | Theorems.hex_0c.hex_4a.Thm_GlobalTheory_MiTop_Scale_rank_one
-- name    : GlobalTheory.MiTop.Scale.rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:02.36403+00:00
-- url     : https://prove2.me/theorems/0c4a073d-efcc-5386-a407-62fc4b3a96e9
-- title:
--   Scale: rank one
-- statement:
--   The Scale construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntOfKeeps.lean#L73-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntOfKeeps.lean#L73-L95

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegral
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMem
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0d.hex_cd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_rank_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open GlobalTheory.GoodPos
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.Scale
variable {D : D7}

theorem GlobalTheory.MiTop.Scale.rank_one {Z S : HSp D} {ζ₀ : Fin Z.rank → D.host.E} {LZ : Lat Z} {LS : Lat S} (hLZ : IsSelfDualC Z LZ)
    (hLS : IsSelfDualC S LS) {x : Pl D} {α : (AE D)ˣ}
    (hα : ∀ y, y ∈ latA Z LZ (· = x) ↔ ((α⁻¹ : (AE D)ˣ) : AE D) • y ∈ latV Z LZ (· = x))
    (hμ : ∀ a ∈ idAt D (· = x), a • ratV ζ₀ ∈ latV Z LZ (· = x) ↔ a ∈ intAt D (· = x)) {s' : Fin S.rank → AE D}
    (hs' : s' ∈ latV S LS (· = x)) : ∃ w ∈ latO S Z (LS : Set _) (LZ : Set _) (· = x), ∀ y,
      (show Matrix (Fin Z.rank) (Fin S.rank) (AE D) from w) *ᵥ y = ((α : AE D) * hermAt S y s') • ratV ζ₀ := by sorry
