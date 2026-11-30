-- Prove2me | Theorems.hex_11.hex_38.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_tiedZSt_of
-- name    : Formalism.MainNotions.Gaps.FamilyHypotheses.tiedZSt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:58:57.990695+00:00
-- url     : https://prove2.me/theorems/1138f033-876c-53ea-aa4b-7a8f2aae2af3
-- title:
--   Family Hypotheses: tied ZSt of
-- statement:
--   The Family Hypotheses construction uses the tied ZSt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L219-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L219-L227

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)

theorem Formalism.MainNotions.Gaps.FamilyHypotheses.tiedZSt_of {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {large₂ : SizeData₂ D} {H : KHyp} {C2 A2 CR CT Gc : ℝ}
    (hS : ScalSt F I dat hI iW hiW hinj EX large₂ H C2 A2 CR CT) (h2n : IntegralityFamily F I dat hI iW hiW hinj EX large₂ H C2 A2 CR CT)
    (hG : ∀ po ∈ ({D.host.pde, D.host.pde'} : Set ℕ), ∀ PLam : ℝ, PLam ≤ 1009 * Zb D large₂ → WeightAlgebra.Gc large₂ (toWeightFamilies F) PLam po ≤ Gc) :
    TiedZSt F I dat hI iW hiW hinj EX large₂ H C2 A2 CR CT Gc := by sorry
