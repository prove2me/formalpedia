-- Prove2me | Theorems.hex_0d.hex_3a.Thm_GlobalTheory_RowReal_defNode_cart_onb_all
-- name    : GlobalTheory.RowReal.defNode_cart_onb_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:04:14.655483+00:00
-- url     : https://prove2.me/theorems/0d3a859b-367f-55db-8734-0a5db6b22a75
-- title:
--   Row Real: def Node cart onb all
-- statement:
--   The Row Real construction uses the def Node cart onb all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefiniteNodeCartanOrthonormalBasisAllPlaces.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefiniteNodeCartanOrthonormalBasisAllPlaces.lean#L51-L56

import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteNodeCartanOrthonormalBasisAllPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.RowReal.defNode_cart_onb_all : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ0 : T}, L.Is μ0 →
    ∀ (W : G.Weil) (X : Node), DefNode D.R.m X → ∀ ρ,
    IsCartanInv (gramAt D (G.V X) ρ) (W.cart X ρ) ∧ IsONBasis (gramAt D (G.V X) ρ) (W.cart X ρ) (W.onb X ρ) (G.V X).rank ∧
    IsCartanInv (gramAt D (negSp (G.V X)) ρ) (-W.cart X ρ) ∧
      IsONBasis (gramAt D (negSp (G.V X)) ρ) (-W.cart X ρ) (W.onb X ρ) 0 := by sorry
