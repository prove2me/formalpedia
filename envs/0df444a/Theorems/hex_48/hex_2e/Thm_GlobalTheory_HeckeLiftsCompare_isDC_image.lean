-- Prove2me | Theorems.hex_48.hex_2e.Thm_GlobalTheory_HeckeLiftsCompare_isDC_image
-- name    : GlobalTheory.HeckeLiftsCompare.isDC_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:04.211217+00:00
-- url     : https://prove2.me/theorems/482e1bd9-0280-5740-8ffa-7cfdff5b3aba
-- title:
--   Hecke Lifts Compare: is DC image
-- statement:
--   The Hecke Lifts Compare construction uses the is DC image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean#L43-L61

import Mathlib
import Definitions.hex_33.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalTransferIntertwiners
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalizationParts
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.HeckeLiftsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeckeLiftsCompare.isDC_image {H G : Type} [Group H] [Group G] [DecidableEq G] (φ : H →* G) (N J₀ : Subgroup H) (J : Subgroup G)
    (hs : ∀ x, ∃ g ∈ N, φ g = x) (hJ : ∀ g, g ∈ N → (φ g ∈ J ↔ g ∈ J₀)) (hJN : ∀ g ∈ J₀, g ∈ N)
    {α : H} (hα : α ∈ N) {R : Finset H} (hR : ∀ a ∈ R, a ∈ N) (h : Bridge.IsDC J₀ α R) :
    Bridge.IsDC J (φ α) (R.image φ) := by sorry
